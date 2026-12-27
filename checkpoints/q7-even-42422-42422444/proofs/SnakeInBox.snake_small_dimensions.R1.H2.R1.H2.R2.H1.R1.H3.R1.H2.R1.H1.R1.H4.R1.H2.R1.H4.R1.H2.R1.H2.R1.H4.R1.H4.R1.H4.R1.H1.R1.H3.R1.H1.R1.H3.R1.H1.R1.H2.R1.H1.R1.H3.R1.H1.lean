import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38893 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12080021515) (lf 8781505944386189901844) (lf 90117)) (node (lf 15235113123) (lf 1032250) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 9150611993433217990732) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317645164718) (lf 1130514569895690302) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 900799099506311300) (lf 9060565050) (lf 738675003700281370) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 9150395803058917769260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679561) (lf 1130485978969063432) (lf 1679561) (lf 1679561)) (node (lf 2007277) (lf 6124994647185017716744) (lf 2007277) (lf 2007277))) (node (node (lf 1187977) (lf 109961632350236) (lf 7010591501604692099110) (lf 1187977)) (node (lf 34638441930791) (lf 8456192054) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401673) (lf 1130514567077117972) (lf 5973401673) (lf 5973401673)) (node (lf 3227943) (lf 8781505937789120135176) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 8486484144393913319452) (lf 999907975907491910) (lf 50031738724379)) (node (lf 15235326147) (lf 1117024657037197370) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 1130494776941264932) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490135) (lf 7453250294686092181516) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597573) (lf 14630871130) (lf 792716001010778134) (lf 1597573)) (node (lf 1026919682161262724) (lf 126457259802696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99739700883462732043010058) (lf 1080980467258097748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 1103500669249847366) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 954873081225707592) (lf 90166933094432) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 900814491930394668) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 1103490769484300296) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 7969687068957837836296) (lf 3252619) (lf 3252619))) (node (node (lf 3557007381) (lf 774704904928591900) (lf 792726999885283370) (lf 3557007381)) (node (lf 8120705081) (lf 1117010363385823286) (lf 8120705081) (lf 8120705081)) (node (lf 1117012018962530504) (lf 1130504671606538262) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260721) (lf 999873891047030792) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 8855419045659984740416) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1130496976098770982) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309929) (lf 6493929535256949604372) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 918828887084204043) (lf 747680008495218710) (lf 4630585349)) (node (lf 58827831877675) (lf 14227947604) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980293) (lf 8855464095949909688410) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 1130534362850115672) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 1026938371845161046) (lf 972885277557686304) (lf 385041)) (node (lf 132504104607919) (lf 8043645206227906461748) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 1130488178260787212) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 7453223270889304653832) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248516) (lf 85770363125788) (lf 7305766438277950718008) (lf 954862087519248516)) (node (lf 69823216705591) (lf 900825483422728250) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 1130496975293464602) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3506491) (lf 666609717644263436) (lf 3506491) (lf 3506491))) (node (node (lf 4228128799) (lf 112162266251316) (lf 4228128799) (lf 4228128799)) (node (lf 47834058006599) (lf 9150503904843137646664) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 1130511270018580522) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408249) (lf 7969687075554907602964) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7231862348606289805445) (lf 105562176487478) (lf 7969849206241004863510) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 126459138850916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1080989263351119972) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 5682263782215928414216) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 7969759141945038684196) (lf 1695879)) (node (lf 12148170899) (lf 8486484157588052852788) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1130534357749841932) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195163) (lf 765686710423339016) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 7896107269240841109532) (lf 891817186803892286) (lf 5972877321)) (node (lf 4362477601) (lf 1035940071326974010) (lf 4362477601) (lf 4362477601)) (node (lf 7181492323) (lf 138000520839200) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 738667307118886924) (lf 3457353) (lf 3457353))) (node (node (lf 4362346513) (lf 14630469686) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489772093574) (lf 1035937872572366920) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1957999) (lf 1103500667773452336) (lf 1957999) (lf 1957999)) (node (lf 85771235573788) (lf 7453223277486374420500) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 548871) (lf 1138742) (lf 7969885233938512265236) (lf 548871)) (node (lf 10773132750418740527108) (lf 119859653066816) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564270277) (lf 1117004866230616140) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 1103512763341062206) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 900825487650652224) (lf 882790193923620890) (lf 1138699)) (node (lf 4228259887) (lf 864785690750566444) (lf 4228259887) (lf 4228259887)) (node (lf 1679505) (lf 1103472077786349576) (lf 1679505) (lf 1679505)) (node (lf 8523604031) (lf 7010438362724686807048) (lf 8523604031) (lf 8523604031))) (node (node (lf 1812127763) (lf 119857237147676) (lf 7969822193439333613606) (lf 1812127763)) (node (lf 34638307581975) (lf 981890277923356726) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 134700107366420) (lf 8120901717) (lf 8120901717)) (node (lf 3195179) (lf 882780300735184904) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 1035913683316555804) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 7896107289032050409536) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 1103483074781839396) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490139) (lf 7969786150348663422988) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597575) (lf 15435874315) (lf 891795194289324054) (lf 1597575)) (node (lf 10846928735012479320070) (lf 13422805064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 8855419057754612645974) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 138001997692998) (lf 2023669) (lf 2023669))) (node (node (lf 95118293082253) (lf 954875280248963148) (lf 972874282441244704) (lf 95118293082253)) (node (lf 16040452263) (lf 8486484153190006341676) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 1103500665089097736) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 792708304429383688) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 8043591149838238384156) (lf 8781505956480817807402) (lf 99516339626131)) (node (lf 16644513972) (lf 119855223881782) (lf 16644513972) (lf 16644513972)) (node (lf 1558295504352788506) (lf 1130512368188047382) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424565) (lf 666609712812425228) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 117659287601196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111478853765) (lf 1026926276613275712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 1130507971215212582) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506539) (lf 7305586274501646270484) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630683653) (lf 1080958476085461003) (lf 7305703369191469744150) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 125358687682646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 8855473103149164445786) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 134706147213416) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 1117010364392734806) (lf 909835981346619424) (lf 647215)) (node (lf 132504104607889) (lf 9150503893848021368884) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098995421161226388) (lf 1130494775330652172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162383) (lf 6789149491433807593480) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 981870486714007580) (lf 882806689014251576) (lf 86871553228934)) (node (lf 96114251527134608588390430) (lf 981890277923356730) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14967070927) (lf 1130511268944838682) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 6272568601973985820684) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 9150539933640156676168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860028488) (lf 1130525563669954602) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3187075) (lf 765693303332274196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 116557561364534) (lf 7969876227838769135638) (lf 319495)) (node (lf 130304007577771) (lf 15301853284) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958095) (lf 9150666050922397696102) (lf 1958095) (lf 1958095)) (node (lf 16577781975) (lf 6493920521460625080328) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574581133446) (lf 136347495776267) (lf 7969786163542802956324) (lf 7600842271574581133446)) (node (lf 1387139475112869924) (lf 9150666023434607001652) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653068487) (lf 1130488178797658132) (lf 135804653068487) (lf 135804653068487)) (node (lf 3440925) (lf 7010591485112017682440) (lf 3440925) (lf 3440925))) (node (node (lf 5972959253) (lf 900805695837372444) (lf 972881980096708670) (lf 5972959253)) (node (lf 12953567408) (lf 116556688949306) (lf 12953567408) (lf 12953567408)) (node (lf 15504007363) (lf 134703328296992) (lf 15504007363) (lf 15504007363)) (node (lf 3375437) (lf 882782497342226444) (lf 3375437) (lf 3375437))) (node (node (lf 2885984291) (lf 16107044918) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 1080973869248757832) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929839) (lf 138000521297968) (lf 62129856929839) (lf 62129856929839)) (node (lf 954848888546885643) (lf 7969741118750436147220) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 286739) (lf 12886040640) (lf 909808495569223700) (lf 286739)) (node (lf 125906229436579) (lf 131954281152576) (lf 125906229436579) (lf 125906229436579)) (node (lf 972888033719779464) (lf 9150548947436481200212) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161841) (lf 1130514570298343492) (lf 7584161841) (lf 7584161841))) (node (node (lf 614411) (lf 1035933476472012864) (lf 6789149501329412243482) (lf 614411)) (node (lf 7449468971) (lf 94566456180780) (lf 7449468971) (lf 7449468971)) (node (lf 16174882961) (lf 1103478674856214536) (lf 16174882961) (lf 16174882961)) (node (lf 1040449) (lf 7969669054559328321544) (lf 1040449) (lf 1040449))) (node (node (lf 14161191059) (lf 131951865233436) (lf 8191210143922015158310) (lf 14161191059)) (node (lf 1515577) (lf 1116998268757737526) (lf 1515577) (lf 1515577)) (node (lf 136903762043093) (lf 134700240994326) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375405) (lf 8191246156226359771144) (lf 3375405) (lf 3375405))) (node (node (lf 120407194837147) (lf 1116978477548781596) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505183301) (lf 8412634137495366893632) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 1130512369127571492) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342687) (lf 7231979437793722482700) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335443) (lf 16107044875) (lf 6272631657866327261206) (lf 1335443)) (node (lf 95668720124038) (lf 125358016593996) (lf 95668720124038) (lf 95668720124038)) (node (lf 981896882577490058) (lf 8855473100950141190230) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 112157300195339) (lf 972878680487821344) (lf 112711552835717)) (node (lf 62126769446957) (lf 1080958477025542188) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 134699302060040) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 891787497707929608) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 909820590197129258) (lf 117108525670533)) (node (lf 1414164371814629418) (lf 1080990361923141686) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1126021967331868826) (lf 1130525562327777302) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359031) (lf 6493920523659648335884) (lf 3359031) (lf 3359031))) (node (node (lf 86321998758028) (lf 11543593004) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377182341) (lf 1080969471202246720) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 1130514568285077542) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309935) (lf 675621314945531924) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 900818890580885556) (lf 7231952421693516349462) (lf 11074084997)) (node (lf 95669055742090) (lf 136353804124246) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886822541) (lf 9150666044325327929434) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023543) (lf 630578716770140168) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 119853881704455) (lf 111057654333472) (lf 1302673)) (node (lf 8855301943827497320592) (lf 8486457135990288580660) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 1103483073171226636) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293455) (lf 747672311913824264) (lf 3293455) (lf 3293455))) (node (node (lf 2214780949) (lf 85770363158556) (lf 972878681561825336) (lf 2214780949)) (node (lf 12886466718) (lf 1080969471201902650) (lf 12886466718) (lf 12886466718)) (node (lf 122610245099727) (lf 1130525562596212762) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342661) (lf 6272586616372495335436) (lf 3342661) (lf 3342661))) (node (node (lf 10671579287) (lf 136351522422836) (lf 10671579287) (lf 10671579287)) (node (lf 118210990497987) (lf 963880279876485192) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630361895557480490) (lf 1103483075587145776) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 109960223064075) (lf 882786895388737556) (lf 109960223064075) (lf 109960223064075)))) (node (node (node (lf 1368199) (lf 105557411708935) (lf 7453376400973216923670) (lf 1368199)) (node (lf 97318390243469) (lf 15436071014) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 131949851967594) (lf 14966972615) (lf 14966972615)) (node (lf 13872496543862660726840) (lf 7305577260705321746440) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3288473613) (lf 131949851967499) (lf 7969849213937586257956) (lf 3288473613)) (node (lf 101716973740197) (lf 109955995090998) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1130493676355878932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211553) (lf 8191183105831576469512) (lf 3211553) (lf 3211553))) (node (node (lf 3825475593) (lf 8043735265026314502172) (lf 891820485338775620) (lf 3825475593)) (node (lf 4765294659) (lf 119855223881786) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 134703730999328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391829) (lf 76972793528332) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 13422362682) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1080973870188331080) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833871) (lf 1103489673193881656) (lf 61030076833871) (lf 61030076833871)) (node (lf 85769020735495) (lf 7305739396888977145876) (lf 85769020735495) (lf 85769020735495))))) (node (node (node (node (lf 1106053) (lf 14228185172) (lf 7010456384819777716246) (lf 1106053)) (node (lf 125906229436549) (lf 116561655005256) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 1035944469642133588) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177905) (lf 134703328591940) (lf 16175177905) (lf 16175177905))) (node (node (lf 1663115) (lf 105561572507655) (lf 909811794104107034) (lf 1663115)) (node (lf 11879702699) (lf 7822320301741961707564) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1103486371437723656) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 693629111553441800) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 774704901707366428) (lf 909818391173873702) (lf 12013756563)) (node (lf 8120639543) (lf 112158642372662) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 1130494776001740822) (lf 14564368585) (lf 14564368585)) (node (lf 3522861) (lf 909801898499457032) (lf 3522861) (lf 3522861))) (node (node (lf 981871590655615114) (lf 1116978477951549468) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 97926681079912863791333380) (lf 8855392024062220468288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 1130525563267301412) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 5682272796012252938260) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 1106046) (lf 738672809240461334) (lf 1089541)) (node (lf 1035923583015338118) (lf 117661971955796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 182524098199620) (lf 1117010363385987158) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023603) (lf 1103503968992739416) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 1026937272333533268) (lf 882809985133166624) (lf 7527046280383705464964)) (node (lf 91882494649641645491191824) (lf 1080962874132054068) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522401300) (lf 1103463281961631756) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293449) (lf 74773770272776) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 981870486713974812) (lf 7969876242132420296752) (lf 954848892909928580)) (node (lf 35738356244535) (lf 8456585270) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 134700509429786) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359035) (lf 7305577262904345001996) (lf 3359035) (lf 3359035))) (node (node (lf 10537304204) (lf 12080037940) (lf 10537304204) (lf 10537304204)) (node (lf 8412670170696942895236) (lf 1080969472141819968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 137999850209318) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424627) (lf 6789095454835348815892) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221601413) (lf 963869285632622644) (lf 828744801788035094) (lf 13221601413)) (node (lf 26941055131685) (lf 14630600794) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8855473108646722584676) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 1035953267681312868) (lf 130849266532384) (lf 1433739)) (node (lf 3959857203) (lf 8043744285419708792884) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1130514566540247052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 7305676339897124077576) (lf 3277079) (lf 3277079))) (node (node (lf 2214780937) (lf 9150449837458353291292) (lf 7969876249829001691198) (lf 2214780937)) (node (lf 1581121) (lf 1035937872303685690) (lf 1581121) (lf 1581121)) (node (lf 1818840) (lf 137999715434528) (lf 1818840) (lf 1818840)) (node (lf 3260743) (lf 7305604284502109274124) (lf 3260743) (lf 3260743))) (node (node (lf 14966579351) (lf 13422362678) (lf 14966579351) (lf 14966579351)) (node (lf 127008023109831) (lf 1026930673317609544) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676941) (lf 1103490772168654896) (lf 15906676941) (lf 15906676941)) (node (lf 774704907143184412) (lf 6272631656766815633428) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4899086345) (lf 117657073008698) (lf 7969903249436533407766) (lf 4899086345)) (node (lf 792728653582860428) (lf 136355548954736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695949) (lf 1130480481410842632) (lf 1695949) (lf 1695949)) (node (lf 1121531563521802424) (lf 666607518621007880) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731940489) (lf 98966515908636) (lf 972867686445547556) (lf 9731940489)) (node (lf 1098979476296319140) (lf 125351036928054) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 1103483073708097556) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 7305766411889671651336) (lf 3178789) (lf 3178789))) (node (node (lf 10330573028833030750228) (lf 9150539909450900865052) (lf 1071964470836527172) (lf 10330573028833030750228)) (node (lf 6644359235) (lf 1080990361923141690) (lf 6644359235) (lf 6644359235)) (node (lf 1603338648727093284) (lf 138003608223776) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539285) (lf 7969732107153134878732) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 15435874362) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 9150548943038434689100) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058063) (lf 134702523285560) (lf 132507192058063) (lf 132507192058063)) (node (lf 11543830572) (lf 7305766418486741418004) (lf 11543830572) (lf 11543830572)))))) (node (node (node (node (node (lf 155653) (lf 12080734260) (lf 7453367392674450538516) (lf 155653)) (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 112158642618444) (lf 14564270279) (lf 14564270279)) (node (lf 131957436039342) (lf 1130522266477199422) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 109960357789828) (lf 9329000506) (lf 765696601867157530) (lf 109960357789828)) (node (lf 1433647) (lf 94561892745260) (lf 1433647) (lf 1433647)) (node (lf 16174915785) (lf 1130488177992351752) (lf 16174915785) (lf 16174915785)) (node (lf 16779215084) (lf 6272568599774962565128) (lf 16779215084) (lf 16779215084))) (node (node (lf 1450129) (lf 112160655638556) (lf 7231952430489609371686) (lf 1450129)) (node (lf 34638441930775) (lf 900825483422728246) (lf 34638441930775) (lf 34638441930775)) (node (lf 8120901719) (lf 1103500665894404116) (lf 8120901719) (lf 8120901719)) (node (lf 3260711) (lf 7305793433487435923464) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 981870487788011548) (lf 8781650087062056714310) (lf 50031738740763)) (node (lf 13624729795) (lf 131949851967546) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 1130496975964553252) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3359067) (lf 7969759128750899150860) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138823) (lf 15301927012) (lf 828744798566613014) (lf 1138823)) (node (lf 8412526040113556504708) (lf 13422641224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 1117009264277127252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1130522267014070342) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 963880280480464968) (lf 828753594659684384) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 8855392013067104190508) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1130512367248523272) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 8191047997842755108872) (lf 3260675) (lf 3260675))) (node (node (lf 5704491029) (lf 8855211860285916020764) (lf 7231979454286396899370) (lf 5704491029)) (node (lf 136902151184565) (lf 117656200593462) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 1130507970141470742) (lf 1794139) (lf 1794139)) (node (lf 3309873) (lf 1071931485487693832) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 109962706092076) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747322053) (lf 9150566950839874437184) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 1130500274633703462) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342697) (lf 6789077440436839301140) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 963864884028997643) (lf 6494019608349008805910) (lf 1409392645)) (node (lf 32438747488291) (lf 131955623329876) (lf 32438747488291) (lf 32438747488291)) (node (lf 15906480331) (lf 9150612001129799385178) (lf 15906480331) (lf 15906480331)) (node (lf 1859763) (lf 134705073422430) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 1026938369496236043) (lf 999906875724562464) (lf 647185)) (node (lf 106114751766673) (lf 9150449850652492824628) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 137998104789004) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260685) (lf 7969732104954111623176) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 864776894657544220) (lf 7969849224932702535736) (lf 1237015)) (node (lf 69823216705583) (lf 918839882200645690) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382309134366) (lf 1130500273828397082) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162431) (lf 8781316788803793485836) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 918844283602698312) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 1130512369530224682) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 8191048004439824875540) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 105557411676171) (lf 8191210135125922136086) (lf 1105927)) (node (lf 1351104630041640972) (lf 15301689444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 1117018060370149476) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 666607513789169672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433759) (lf 126452897923174) (lf 765702103586127908) (lf 1433759)) (node (lf 98968060313746) (lf 8855419039062914973748) (lf 98968060313746) (lf 98968060313746)) (node (lf 119311441649815) (lf 1103464382010146836) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244315) (lf 7305703361494888349704) (lf 3244315) (lf 3244315))) (node (node (lf 5973155863) (lf 8043681221830785957916) (lf 8781541996272953114686) (lf 5973155863)) (node (lf 106115691389105) (lf 112157300195386) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 134702522892320) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 765688905285763084) (lf 3162443) (lf 3162443))) (node (node (lf 10625612834976808796176) (lf 15301640246) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486466157489704943750) (lf 8855473093253559795784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 1130522265537675312) (lf 62129856929895) (lf 62129856929895)) (node (lf 864776894657298439) (lf 7969732111551181389844) (lf 864776894657298439) (lf 864776894657298439))))) (node (node (node (node (lf 155659) (lf 1105978) (lf 8191246162823429537812) (lf 155659)) (node (lf 10773348923200854310916) (lf 125357211287616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 8043744303011894837332) (lf 13490495625) (lf 13490495625)) (node (lf 7584211049) (lf 1130534361105285182) (lf 7584211049) (lf 7584211049))) (node (node (lf 106507) (lf 918839886428602432) (lf 891797393312579610) (lf 106507)) (node (lf 7449485359) (lf 900814488306401324) (lf 7449485359) (lf 7449485359)) (node (lf 16174915729) (lf 1130493675550572552) (lf 16174915729) (lf 16174915729)) (node (lf 69826438225983) (lf 7231799291609604079624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 125354795368476) (lf 8191183122324250886182) (lf 10134659219)) (node (lf 65424633159703) (lf 1026926274868150326) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 137998642249748) (lf 8120901705) (lf 8120901705)) (node (lf 3244331) (lf 8781532959386884407304) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 8855473069064303984668) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 8043681241621995257920) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455)) (node (lf 3162463) (lf 792710507210866700) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204363) (lf 1106026) (lf 972859988789952534) (lf 1204363)) (node (lf 10847144907794593103878) (lf 116561923440716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 9150566962934502342742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 1130534361642156102) (lf 2056437) (lf 2056437))) (node (node (lf 112710479126669) (lf 963882479503720524) (lf 96764002959392) (lf 112710479126669)) (node (lf 16040583343) (lf 981879283881033772) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1130522262853320712) (lf 14430134419) (lf 14430134419)) (node (lf 3416479) (lf 828737101985218568) (lf 3416479) (lf 3416479))) (node (node (lf 117108525670547) (lf 8412526031313100505116) (lf 7969876238833885413418) (lf 117108525670547)) (node (lf 16644571321) (lf 125351439925302) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 1130514567211335702) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717))) (node (node (lf 1279038238836817932) (lf 119858310889516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 1035933474525855808) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 1103489671985922086) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539307) (lf 7453160227091591118868) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630814725) (lf 94567329153068) (lf 7969786155846221561878) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 126458199326806) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906480325) (lf 1035947769519194202) (lf 15906480325) (lf 15906480325)) (node (lf 2007269) (lf 138004682096744) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 117657073336406) (lf 972886377069330464) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 918833288486420532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070629994644) (lf 1130496974353940492) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211535) (lf 7231871349203642138632) (lf 3211535) (lf 3211535))) (node (node (lf 963857191810515078) (lf 85769020981276) (lf 8781532985775163473976) (lf 963857191810515078)) (node (lf 96114251522628260181950494) (lf 1026926274868150330) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070879) (lf 1130512368456482842) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 954873080621727816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076604459) (lf 134701583761450) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 792714901499150356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 117657073008694) (lf 8191237156723686408214) (lf 581639)) (node (lf 95119232770189) (lf 15435907174) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1080990362862747750) (lf 13893198023) (lf 13893198023)) (node (lf 136356019618006) (lf 6789068426640514777096) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1187857) (lf 9329164394) (lf 792723701350400036) (lf 1187857)) (node (lf 1387139475112869908) (lf 1080962875072053300) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122609976533143) (lf 134700106776596) (lf 122609976533143) (lf 122609976533143)) (node (lf 3473693) (lf 7231952413996934955016) (lf 3473693) (lf 3473693))) (node (node (lf 3825377289) (lf 9150503880653881835548) (lf 8781623061066245931070) (lf 3825377289)) (node (lf 106115624272048) (lf 117656200593466) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 138001863180320) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 891789696731185164) (lf 3457357) (lf 3457357))) (node (node (lf 2886000675) (lf 16643981366) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1117002666804592712) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 1130534360165761072) (lf 69826572574823) (lf 69826572574823)) (node (lf 954848892238331932) (lf 6494019607249497178132) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 548883) (lf 13422878792) (lf 972858890352525332) (lf 548883)) (node (lf 99517413499013) (lf 136352327729216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 963886876946251860) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 1103500669115629636) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155211) (lf 105562445267008) (lf 7453250302382673575962) (lf 1155211)) (node (lf 4228243495) (lf 7379562415175108132908) (lf 4228243495) (lf 4228243495)) (node (lf 1974417) (lf 1130500272620437512) (lf 1974417) (lf 1974417)) (node (lf 991345) (lf 8191029983444245594120) (lf 991345) (lf 991345))) (node (node (lf 10403111059) (lf 136349911810076) (lf 8781505954281794551846) (lf 10403111059)) (node (lf 3825655861) (lf 105561572507702) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 137998775877654) (lf 14564384969) (lf 14564384969)) (node (lf 3440941) (lf 891787499989942280) (lf 3440941) (lf 3440941))) (node (node (lf 120407060603027) (lf 85770363551772) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 9150503900445091135552) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1103492970386636836) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 7969849200743446724620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 16107266160) (lf 6493992586751244533782) (lf 1597587)) (node (lf 1035923583015338118) (lf 126457528238156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 9150621006130030886998) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 134703731245130) (lf 2056439) (lf 2056439))) (node (node (lf 112711552966797) (lf 1080976068271767563) (lf 999900278654697504) (lf 112711552966797)) (node (lf 62125695672337) (lf 1116987274044571692) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522516036) (lf 137997836943368) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211529) (lf 909801896485847048) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 810733703289798684) (lf 7969849220534656024624) (lf 117110136348821)) (node (lf 1414164371814629402) (lf 1117019159478976566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1126021967331803290) (lf 134700241584150) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408183) (lf 6789068428839538032652) (lf 3408183) (lf 3408183))) (node (node (lf 10537353364) (lf 131952938975276) (lf 10537353364) (lf 10537353364)) (node (lf 8412670172896167502018) (lf 1116998268758081600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 1130522264866586662) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342703) (lf 6051225691885624573972) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 954862082686615563) (lf 7305739397988488773654) (lf 13221568645)) (node (lf 94569476931722) (lf 14362329174) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062962225558880396) (lf 1080983765792981082) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523817079) (lf 6051162634893771505672) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 119856096428122) (lf 118754235842592) (lf 1433745)) (node (lf 1080969475564880016) (lf 8855392017465150701620) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48934106488855) (lf 1130507969470382092) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 8781397851398063046664) (lf 3326223) (lf 3326223))) (node (node (lf 1543675913) (lf 7379562406379015110684) (lf 8781623057767711047736) (lf 1543675913)) (node (lf 105565935485086) (lf 1116998268757737530) (lf 105565935485086) (lf 105565935485086)) (node (lf 122610245099679) (lf 137999044902938) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162439) (lf 6789095450437302304780) (lf 3162439) (lf 3162439))) (node (node (lf 12819095707) (lf 12080627764) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 9150566955237920948296) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177957) (lf 1130507971886301232) (lf 16175177957) (lf 16175177957)) (node (lf 10470121500) (lf 891794094777696276) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1630343) (lf 105557411708939) (lf 7969885235038023893014) (lf 1630343)) (node (lf 130304007577765) (lf 16107044970) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 136347898544234) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 7453151213295266594824) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214731785) (lf 131950724497520) (lf 8781505953182282924068) (lf 2214731785)) (node (lf 101716973740181) (lf 116553870164022) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 1130494775867523092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244321) (lf 828737105206640648) (lf 3244321) (lf 3244321))) (node (node (lf 5972959241) (lf 8412670146501176623132) (lf 909834883848290372) (lf 5972959241)) (node (lf 5033730115) (lf 1035953265466703930) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 138002265882656) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424597) (lf 6272631652368769122316) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 13690830906) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 1117002667207360584) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324303) (lf 1103490772705525816) (lf 69826438324303) (lf 69826438324303)) (node (lf 1116978477548142599) (lf 7969822183543728963604) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 1138821) (lf 14228217940) (lf 7969687076654419230742) (lf 1138821)) (node (lf 810742502000967812) (lf 117661166649416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979623499) (lf 8855473099850629562452) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507124990128) (lf 1103512763743715396) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1155085) (lf 105562176995392) (lf 882795691481792544) (lf 1155085)) (node (lf 11879702695) (lf 8486403088396713525292) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1130507969201946632) (lf 6107603027) (lf 6107603027)) (node (lf 3195139) (lf 6272586614173472079880) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 7379472334386467536924) (lf 8781559997477323096102) (lf 14161240211)) (node (lf 4362543157) (lf 1080980466318344246) (lf 4362543157) (lf 4362543157)) (node (lf 16711885013) (lf 1130496975025029142) (lf 16711885013) (lf 16711885013)) (node (lf 3178801) (lf 8191327221019652587528) (lf 3178801) (lf 3178801))) (node (node (lf 981870491076804746) (lf 98967589650476) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 134701181108260) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457381) (lf 675621310113693716) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 1032203) (lf 6789149499130388987926) (lf 872488965)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (node (lf 182524098199564) (lf 117656200757334) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056419) (lf 134704670769240) (lf 2056419) (lf 2056419))) (node (node (lf 7527046286980976582794) (lf 981902375571374166) (lf 972881979022753824) (lf 7527046286980976582794)) (node (lf 11216124835161333678096) (lf 98964502659124) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530437) (lf 1130484879725854732) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217))) (node (node (lf 954862087519248530) (lf 1035913683047727132) (lf 882802290967740464) (lf 954862087519248530)) (node (lf 69823350956091) (lf 1117024657037197366) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 137999044313114) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 12080070708) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1116998269160849472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 1130534359494672422) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506547) (lf 7010456383720266088468) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 981883684142137396) (lf 8781478923887937257494) (lf 11074183301)) (node (lf 26941055131661) (lf 131956025983066) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 9150621013826612281444) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 7453115184498247565320) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 125351439925259) (lf 6789149506826970382372) (lf 1695883)) (node (lf 3959873587) (lf 8855401024664405458996) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1130525561656688652) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 7453250292487068925960) (lf 3293463) (lf 3293463))) (node (node (lf 3825475607) (lf 864776898818342940) (lf 882809987549134910) (lf 3825475607)) (node (lf 35738356162593) (lf 1080973869248479290) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 137999849668640) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 7453178237092054122508) (lf 3293511) (lf 3293511))) (node (node (lf 14966841503) (lf 13690830902) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 8855464086054305038408) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 1130512369932877872) (lf 15906676909) (lf 15906676909)) (node (lf 810733704162213916) (lf 6493992585651732906004) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 9740205138888510980100) (lf 119855827861562) (lf 972859989864153110) (lf 9740205138888510980100)) (node (lf 1062946280693907620) (lf 16107159664) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695945) (lf 1103463281693196296) (lf 1695945) (lf 1695945)) (node (lf 136905573990584) (lf 5682272789415183171592) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11879456909) (lf 10469425180) (lf 6789167522324991524902) (lf 11879456909)) (node (lf 1098979476296319124) (lf 126450682773558) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603593) (lf 1130504671472320532) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 7969849198544423469064) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 954848891365916700) (lf 909835983359918150) (lf 1269787)) (node (lf 13356277955) (lf 126452293746746) (lf 13356277955) (lf 13356277955)) (node (lf 130307497681061) (lf 16442523680) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359063) (lf 738667311682322444) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 868410) (lf 12013854883) (lf 12013854883)) (node (lf 12101532535098123534404) (lf 963882478899740748) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132507192058031) (lf 1130534360702631992) (lf 132507192058031) (lf 132507192058031)) (node (lf 11543085067) (lf 7969849205141493235732) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 286725) (lf 1105974) (lf 882786897804951572) (lf 286725)) (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512009) (lf 9150666036628746534988) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317645164718) (lf 1130525565012131902) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 109960827576454) (lf 9060728890) (lf 828746997589868570) (lf 109960827576454)) (node (lf 3288719403) (lf 864785690750533676) (lf 3288719403) (lf 3288719403)) (node (lf 13758963857) (lf 134699301470216) (lf 13758963857) (lf 13758963857)) (node (lf 8523735135) (lf 6493929528659879837704) (lf 8523735135) (lf 8523735135))) (node (node (lf 1204243) (lf 116558702215196) (lf 7305739406784581795878) (lf 1204243)) (node (lf 31339772698647) (lf 954868679756480566) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 1130522263658627092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 7969876220142187741192) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 9150566931048665137180) (lf 1071965570348154950) (lf 50031738707987)) (node (lf 14161600707) (lf 136347898544186) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1103478676735262756) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440987) (lf 765688909446594572) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204359) (lf 15301640203) (lf 855766396733489174) (lf 1204359)) (node (lf 1026919682631049348) (lf 131954818023496) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99740291233317385855918090) (lf 8412697199984778100822) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1130525565549002822) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 981894678989979720) (lf 972868784883023904) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1103492968507588616) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 738665108095631368) (lf 3285391) (lf 3285391))) (node (node (lf 5704687637) (lf 9150359765465805717532) (lf 7453340383171314171946) (lf 5704687637)) (node (lf 12886417588) (lf 1035947767908483126) (lf 12886417588) (lf 12886417588)) (node (lf 52232909840411) (lf 1103489670912180246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375413) (lf 5534689831825006821388) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 112161729380396) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840344261) (lf 981890280339488832) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846534) (lf 1103483074916057126) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 7010438369321756573716) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 981879282806915079) (lf 7453250300183650320406) (lf 2483134469)) (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758980237) (lf 1026940570264436826) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 138003608305758) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 1035945571099918422) (lf 107759119400992) (lf 385055)) (node (lf 132504104607917) (lf 864790092957876276) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109332) (lf 1103472078054785036) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293453) (lf 738665112659066888) (lf 3293453) (lf 3293453))) (node (node (lf 5838921751) (lf 900805692213379100) (lf 8191210153817619808312) (lf 5838921751)) (node (lf 96111964126363120197550110) (lf 954868679756480570) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 105785658223678075989245982) (lf 1130504671874973722) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244351) (lf 675616912067182604) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 7896161336625625464904) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960349040712) (lf 1130514568553513002) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473785) (lf 693635713455046676) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 109960223064118) (lf 855766399552307222) (lf 73735)) (node (lf 97318390292645) (lf 131956697071716) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695943) (lf 1080990361923174502) (lf 1695943) (lf 1695943)) (node (lf 16712130791) (lf 6124985639985762959368) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 126452293746699) (lf 6789194542823244169252) (lf 1695903)) (node (lf 1482805) (lf 9150566944242804670516) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 1130485979774369812) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277083) (lf 7969786148149640167432) (lf 3277083) (lf 3277083))) (node (node (lf 2214764553) (lf 8412616103305648078876) (lf 7969903271426765963326) (lf 2214764553)) (node (lf 106115624272048) (lf 112158642372666) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 138001057775648) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 828739301008474124) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 15435874358) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 9150620998433449492552) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 1130525564072607792) (lf 69826572574827) (lf 69826572574827)) (node (lf 864776899690758172) (lf 738671709728833556) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 286731) (lf 1138746) (lf 891794097059708948) (lf 286731)) (node (lf 99517413499043) (lf 126456722931776) (lf 99517413499043) (lf 99517413499043)) (node (lf 119310502109321) (lf 8412679184486756958292) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856913457) (lf 1103490773510832196) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 221195) (lf 963875882433953856) (lf 972862187813208090) (lf 221195)) (node (lf 3154468903) (lf 981879282807029804) (lf 3154468903) (lf 3154468903)) (node (lf 1974473) (lf 1130494775062216712) (lf 1974473) (lf 1974473)) (node (lf 1040505) (lf 7305586267904576503816) (lf 1040505) (lf 1040505))) (node (node (lf 10403094675) (lf 126454307012636) (lf 8781478932684030279718) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1035933474257109046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 1130534358286712852) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 7453376393276635529224) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 1035913684658733084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 9150485886046581620800) (lf 1613893) (lf 1613893)) (node (lf 57731273482279) (lf 1103489671851704356) (lf 57731273482279) (lf 57731273482279)) (node (lf 3277151) (lf 7010591487311040937996) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 1138794) (lf 999881586956828694) (lf 1335435)) (node (lf 10847144912193109417990) (lf 117661435084876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 927853687049044106) (lf 1026938369899003990) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 1103500669518282826) (lf 2007267) (lf 2007267))) (node (node (lf 95118293049477) (lf 963882476215304203) (lf 855785088431357984) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 9150566939844758159404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1103503963624030216) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 855758700152094728) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283283) (lf 8486313007608072929308) (lf 882798992432857130) (lf 117110136283283)) (node (lf 136352328261812) (lf 125352782102582) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245001371) (lf 1103500666028621846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 6124985642184786214924) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305586188) (lf 125355869110316) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289221) (lf 8855473088855513284672) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 1130511269750145062) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244399) (lf 7969669061156398088212) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9463472261) (lf 98965375074356) (lf 792716004769005590) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 14362165334) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758931085) (lf 1080983764853407834) (lf 13758931085) (lf 13758931085)) (node (lf 2007253) (lf 5460866824533992112136) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 1035947770123173978) (lf 108858631045152) (lf 1187979)) (node (lf 1080969475564880044) (lf 8043735278220454035508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1761367) (lf 1103478675124649996) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7305658325498614562824) (lf 3244303) (lf 3244303))) (node (node (lf 117657878806662) (lf 1080949679992553500) (lf 891813888269008952) (lf 117657878806662)) (node (lf 105565935485086) (lf 1035933474257109050) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967038159) (lf 1130514567479771162) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 7969669056758351577100) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 12080463924) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 963880278534307912) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 138000118644778) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 828743699054985236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 119856096297014) (lf 882787997316579350) (lf 1122439)) (node (lf 130303739125925) (lf 131956831289446) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 1117019159881777254) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7010429355525432049672) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 1117024658043895920) (lf 828752498369429540) (lf 1140957193)) (node (lf 1387137825643986964) (lf 1116991672091082804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571270) (lf 137998641659924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522845) (lf 7305739390291907379208) (lf 3522845) (lf 3522845))) (node (node (lf 5972860937) (lf 918820094346887196) (lf 1071961172301643838) (lf 5972860937)) (node (lf 12953518256) (lf 1035947767908483130) (lf 12953518256) (lf 12953518256)) (node (lf 1035953273856082082) (lf 134703462531104) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490125) (lf 909804095509102604) (lf 3490125) (lf 3490125))) (node (node (lf 3422871587) (lf 1032246) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745223) (lf 109959619362888) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574799) (lf 1103486374658949176) (lf 69826572574799) (lf 69826572574799)) (node (lf 963856091493089308) (lf 7010591491709087449108) (lf 963856091493089308) (lf 963856091493089308))))) (node (node (node (node (lf 548899) (lf 13690830859) (lf 999880488116797460) (lf 548899)) (node (lf 125906229502117) (lf 12885934144) (lf 125906229502117) (lf 125906229502117)) (node (lf 50033081294923) (lf 9150566961834990714964) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192107185) (lf 1130522266879852612) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 1080969472745799744) (lf 7969849208440028119066) (lf 1269899)) (node (lf 7449468967) (lf 9150449846254446313516) (lf 7449468967) (lf 7449468967)) (node (lf 1080977173958426768) (lf 1103483072902791176) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 991297) (lf 675614717875765256) (lf 991297) (lf 991297))) (node (node (lf 12013723795) (lf 10470015004) (lf 7453376409769309945894) (lf 12013723795)) (node (lf 66524279136309) (lf 109959619084342) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 1103472078725873686) (lf 16711885015) (lf 16711885015)) (node (lf 3457325) (lf 8781541966586139164680) (lf 3457325) (lf 3457325))) (node (node (lf 711654513434574986) (lf 9150666010240467468316) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 918839885556187200) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1130514568150859812) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 7969885229540465754124) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 16643981323) (lf 7231862349700968775702) (lf 1597603)) (node (lf 126455045701766) (lf 136353133035596) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 1035945570495938646) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 138002266128458) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 963886877550231636) (lf 101162049536032) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 963869282075590708) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531272257522515988) (lf 1103512759717183496) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227913) (lf 972852292208558088) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 85765799723036) (lf 8781505959779352690736) (lf 117110136283269)) (node (lf 1414162721943142426) (lf 126452293746742) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126020317460381850) (lf 137998776467478) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3424567) (lf 7010429357724455305228) (lf 3424567) (lf 3424567))) (node (node (lf 10537353356) (lf 136350985551916) (lf 10537353356) (lf 10537353356)) (node (lf 7822338331541218279556) (lf 105561572851776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 1130525563401519142) (lf 57731273498697) (lf 57731273498697)) (node (lf 3482023) (lf 6125012668180596998164) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 954862086377865268) (lf 7969822184643240591382) (lf 10000375941)) (node (lf 95668988559498) (lf 125358956118106) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 1117012562812010586) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 6272523563778688778248) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 119855828156506) (lf 1071975465952673824) (lf 1695889)) (node (lf 1080969475564863632) (lf 9150539922645040398388) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232641372183) (lf 1130512367516958732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 6494019600652427411464) (lf 3211543) (lf 3211543))) (node (node (lf 3825393685) (lf 8043645193033766928412) (lf 1071957873766760504) (lf 3825393685)) (node (lf 105565935485086) (lf 105561572507706) (lf 105565935485086) (lf 105565935485086)) (node (lf 1004422578034032798) (lf 1130534358689366042) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211591) (lf 7010456379322219577356) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 475190) (lf 14966579355) (lf 14966579355)) (node (lf 127008023060679) (lf 981894678385999944) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177933) (lf 1103489672657010736) (lf 16175177933) (lf 16175177933)) (node (lf 774704906874748956) (lf 972858889278324756) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 1122313) (lf 105562444922938) (lf 891795196571336726) (lf 1122313)) (node (lf 130304007577741) (lf 16643981418) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1117024657439916144) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437720) (lf 7969660047360073564168) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288473609) (lf 136348502573176) (lf 7969876235535350530084) (lf 3288473609)) (node (lf 99517816152213) (lf 117653516009526) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1130496974890811412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277089) (lf 8781478916191355863048) (lf 3277089) (lf 3277089))) (node (node (lf 5973155873) (lf 8486457122796149047324) (lf 972885278631592004) (lf 5973155873)) (node (lf 5033746499) (lf 125352782102586) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 134704670638112) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473749) (lf 7010501415318493364236) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 14227767354) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 9150539935839179931724) (lf 48933166948361) (lf 48933166948361)) (node (lf 110620845065368920025317422) (lf 1103500668310323256) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85771236130844) (lf 828743702276407316) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1204357) (lf 14362402902) (lf 738672804677025814) (lf 1204357)) (node (lf 1026919682631049378) (lf 119860189937736) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979639883) (lf 1080980466318524500) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 1130534361507938372) (lf 974947) (lf 974947))) (node (node (lf 24740152582149) (lf 105561572507659) (lf 909817289648668704) (lf 24740152582149)) (node (lf 12819243183) (lf 8855337969871575646252) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1103489669972656136) (lf 6107619411) (lf 6107619411)) (node (lf 3219847) (lf 7305604282303086018568) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 7895981168451274506268) (lf 7010555475006696325162) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 116556688949302) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762026697) (lf 1130500273559961622) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211569) (lf 972852293282758664) (lf 3211569) (lf 3211569))) (node (node (lf 981871590588432522) (lf 11543167020) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 954868682575216704) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 1103512761596231716) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506533) (lf 6124994653782087483412) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 1138814) (lf 7305658333195195957270) (lf 1409359877)) (node (lf 25841543503907) (lf 125358553464916) (lf 25841543503907) (lf 25841543503907)) (node (lf 1495237412451287052) (lf 9150666042126304673878) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 138003205652568) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980775231620) (lf 981902372551442443) (lf 999903577189629984) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1080962874132086836) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530389) (lf 1130485979237498892) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178765) (lf 6493992579054663139336) (lf 3178765) (lf 3178765))) (node (node (lf 954862087049461892) (lf 85769020948508) (lf 972874283515314224) (lf 954862087049461892)) (node (lf 69823350956087) (lf 131949851967542) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451359) (lf 1130493676758532122) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440955) (lf 7969660049559096819724) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 105565196386356) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 918844282260521032) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 1130500274902138922) (lf 66528037642341) (lf 66528037642341)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3892756487) (lf 7231979443291280621590) (lf 13221666949)) (node (lf 24741897609229) (lf 136354072559706) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1117018059967381604) (lf 6375989319) (lf 6375989319)) (node (lf 8523800631) (lf 630578721601978376) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 1080989262411497483) (lf 7010528450110397169700) (lf 1302663)) (node (lf 3691405331) (lf 9150548929844295155764) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748119) (lf 134699570495500) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522841) (lf 7969759126551875895304) (lf 3522841) (lf 3522841))) (node (node (lf 5972959255) (lf 7527172387765978988572) (lf 8781532989073698357310) (lf 5972959255)) (node (lf 4362592305) (lf 109959619084346) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 138000118136864) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 7969687071156861091852) (lf 3342663) (lf 3342663))) (node (node (lf 999903581552459926) (lf 14227767350) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 1103492971191943216) (lf 15906480301) (lf 15906480301)) (node (lf 85765531074571) (lf 6789140490831622602772) (lf 85765531074571) (lf 85765531074571)))) (node (node (node (lf 79174032212100) (lf 119856096297018) (lf 8781623039076013375510) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 16644030584) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174932169) (lf 1130484879457419272) (lf 16174932169) (lf 16174932169)) (node (lf 2056411) (lf 675614713043927048) (lf 2056411) (lf 2056411))) (node (node (lf 1187981) (lf 10469457948) (lf 7453250308979743342630) (lf 1187981)) (node (lf 1098977826827436180) (lf 7114014774) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 1130507970007253012) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 8191210127429340741640) (lf 3162407) (lf 3162407))) (node (node (lf 50029859676187) (lf 8043744272225569259548) (lf 8781560015069509140550) (lf 50029859676187)) (node (lf 13624713411) (lf 131948912394298) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 16845176864) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408215) (lf 6789149493632830849036) (lf 3408215) (lf 3408215))) (node (node (lf 15235080355) (lf 16107044922) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 9150566957436944203852) (lf 13490512069) (lf 13490512069)) (node (lf 131957436235982) (lf 1130511271360757822) (lf 131957436235982) (lf 131957436235982)) (node (lf 11543863340) (lf 8191210134026410508308) (lf 11543863340) (lf 11543863340)))))) (node (node (node (node (node (lf 548869) (lf 442379) (lf 7453376399873705295892) (lf 548869)) (node (lf 55528894275589) (lf 117660629778496) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502125705) (lf 1080976069211586636) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407076245678) (lf 138001460822078) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 109960827576452) (lf 9329164346) (lf 855768595756744730) (lf 109960827576452)) (node (lf 3288719399) (lf 94566456148012) (lf 3288719399) (lf 3288719399)) (node (lf 1974477) (lf 137997836353544) (lf 1974477) (lf 1974477)) (node (lf 8523735103) (lf 6789077433839769534472) (lf 8523735103) (lf 8523735103))) (node (node (lf 1812111379) (lf 117658213859356) (lf 7453313359374526644262) (lf 1812111379)) (node (lf 30239992635415) (lf 963875879145439286) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 1130525562193559572) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 8191237149027105013768) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 981870489130188828) (lf 1071967769371410506) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 7822320312737077985344) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473755) (lf 7010555458514021908492) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 15436144742) (lf 882787994900365334) (lf 1335431)) (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8486484176279750525014) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 134703462809670) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81000834017453136398098442) (lf 1026930675263766600) (lf 91266444738592) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 1130514566271811592) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 747672307484590088) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 774704906270769180) (lf 855777394668585002) (lf 46732801187861)) (node (lf 136352328261812) (lf 119853881704502) (lf 136352328261812) (lf 136352328261812)) (node (lf 1558297154224275530) (lf 1130511268676403222) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 5682263784414951669772) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 116559775957036) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377215173) (lf 8855464081656258527296) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 1130504672680280102) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 7231799298206673846292) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630618117) (lf 94565113888779) (lf 7969759134248457289750) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 14228111444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 1035947768177016922) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 1130534363252768862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 1080981567373705302) (lf 1071964470836232224) (lf 647199)) (node (lf 132503030833297) (lf 900818889976905780) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 1130493675819008012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 6272640657369000624136) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 918820090991296540) (lf 855785091249979448) (lf 84023517546408279781031942)) (node (lf 96114251527134608856825886) (lf 963875879145439290) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14967070935) (lf 1130507970409906202) (lf 14967070935) (lf 14967070935)) (node (lf 3277119) (lf 6051207673089068548108) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 954873079279550536) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 1130522265135022122) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3539321) (lf 738671705165398036) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 116553870131211) (lf 7305793441184017317910) (lf 188423)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 1117019159479009382) (lf 1827023) (lf 1827023)) (node (lf 16712130775) (lf 6272559592575707807752) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695919) (lf 131948912394251) (lf 7010555471708161441828) (lf 1695919)) (node (lf 31339638464533) (lf 1116991671688314932) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 1103466581033435156) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293467) (lf 792708308187611144) (lf 3293467) (lf 3293467))) (node (node (lf 3825475605) (lf 9150485866255372320796) (lf 909831585313407038) (lf 3825475605)) (node (lf 12953567416) (lf 1080980466318344250) (lf 12953567416) (lf 12953567416)) (node (lf 15369789603) (lf 138001460477984) (lf 15369789603) (lf 15369789603)) (node (lf 3260747) (lf 855760899175350284) (lf 3260747) (lf 3260747))) (node (node (lf 2617548835) (lf 868406) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1035937873914544200) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929871) (lf 134701986414640) (lf 62129856929871) (lf 62129856929871)) (node (lf 918820090991050763) (lf 6789149498030877360148) (lf 918820090991050763) (lf 918820090991050763))))) (node (node (node (node (lf 548875) (lf 12885426187) (lf 8781541973183208931348) (lf 548875)) (node (lf 125905692565667) (lf 12885770304) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 963886875604074580) (lf 14564270217) (lf 14564270217)) (node (lf 7584210993) (lf 1130512371275055172) (lf 7584210993) (lf 7584210993))) (node (node (lf 352267) (lf 981890281211904064) (lf 84669374922778) (lf 352267)) (node (lf 4228243499) (lf 94565114003500) (lf 4228243499) (lf 4228243499)) (node (lf 1646737) (lf 1130496974085505032) (lf 1646737) (lf 1646737)) (node (lf 1040497) (lf 7453160220494521352200) (lf 1040497) (lf 1040497))) (node (node (lf 12013707411) (lf 10469851164) (lf 7305766428382346068006) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 105560230330422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764553) (lf 1130488178931875862) (lf 119311441764553) (lf 119311441764553)) (node (lf 3309867) (lf 7969885227341442498568) (lf 3309867) (lf 3309867))) (node (node (lf 87421711769747) (lf 1080949679992946716) (lf 87421711769747) (lf 87421711769747)) (node (lf 46734412161093) (lf 900825487046672448) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 1103490771363348516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 828739304229896204) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 16107233392) (lf 82470351667222) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 119860458373196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300426) (lf 1035945569153761366) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 1130522267282505802) (lf 2007251) (lf 2007251))) (node (node (lf 112710479093893) (lf 1026932874287022156) (lf 882806686598234144) (lf 112710479093893)) (node (lf 1450033) (lf 94566456573996) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1130525561388253192) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 882780298318970888) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626117) (lf 8855247889082935050268) (lf 891806191687614506) (lf 99516339626117)) (node (lf 34638576050203) (lf 126450951569462) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868874) (lf 1130522263792844822) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522869) (lf 6272559594774731063308) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 126455380754476) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1035933475868033088) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 8191029990041315360788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 98965375107124) (lf 7010591492808599076886) (lf 10000343173)) (node (lf 783720904639398026) (lf 131955757547606) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480269) (lf 119855224012890) (lf 15906480269) (lf 15906480269)) (node (lf 2007221) (lf 5682227753418909384712) (lf 2007221) (lf 2007221))) (node (node (lf 1187975) (lf 1035947770391609434) (lf 972888576092618784) (lf 1187975)) (node (lf 1080961229026328720) (lf 8412670159695316156468) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106587207) (lf 1130500272888872972) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260687) (lf 7969741112153366380552) (lf 3260687) (lf 3260687))) (node (node (lf 117658348609670) (lf 1116978477548388380) (lf 8781541992974418231352) (lf 117658348609670)) (node (lf 12886466734) (lf 105560230330426) (lf 12886466734) (lf 12886466734)) (node (lf 14967038111) (lf 1130522264061280282) (lf 14967038111) (lf 14967038111)) (node (lf 3178821) (lf 6051225687487578062860) (lf 3178821) (lf 3178821))) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 9150548940839411433544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1130534359763107882) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 855765297221861396) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 9329000502) (lf 8781532967083465801750) (lf 1237127)) (node (lf 130303739125901) (lf 136354877866086) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1117024657037197418) (lf 16040714443) (lf 16040714443)) (node (lf 66527500640313) (lf 7231790284410349322248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214731789) (lf 131950456062064) (lf 7231979450987862016036) (lf 2214731789)) (node (lf 1387139475112755220) (lf 105557411708982) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8191327264458147414166) (lf 1103472078591655956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178785) (lf 7969822176946659196936) (lf 3178785) (lf 3178785))) (node (node (lf 5973155861) (lf 7896161312436369653788) (lf 7969885260326791331908) (lf 5973155861)) (node (lf 1597507) (lf 119853881704506) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 138001997414432) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 972854491231813644) (lf 3375445) (lf 3375445))) (node (node (lf 6644097059) (lf 12885426234) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 9150666034429723279432) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 1130507972423172152) (lf 69826438324327) (lf 69826438324327)) (node (lf 981870486713761803) (lf 7231952420594004721684) (lf 981870486713761803) (lf 981870486713761803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691347020) (lf 693636808134836246) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 112163608428616) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 9150611997831264501844) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194289) (lf 1130525565414785092) (lf 16175194289) (lf 16175194289))) (node (node (lf 1400971) (lf 1116998269764829248) (lf 882790196339834906) (lf 1400971)) (node (lf 7449600047) (lf 864785694911365164) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1130504670667014152) (lf 1728595) (lf 1728595)) (node (lf 925761) (lf 8781325793804024987656) (lf 925761) (lf 925761))) (node (node (lf 14161207443) (lf 774704901438930972) (lf 8781541983078813581350) (lf 14161207443)) (node (lf 4362543159) (lf 1035940071326974006) (lf 4362543159) (lf 4362543159)) (node (lf 136903762043081) (lf 1130493676490096662) (lf 136903762043081) (lf 136903762043081)) (node (lf 3506477) (lf 8191264170624869285896) (lf 3506477) (lf 3506477))) (node (node (lf 8043492070650799079562) (lf 1080949680932519964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 7896161332227578953792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 1103500666968145956) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 972854492306014220) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 16644137080) (lf 7969732112650693017622) (lf 7158066364012550996100)) (node (lf 126455515504774) (lf 13691240524) (lf 126455515504774) (lf 126455515504774)) (node (lf 42336231399437) (lf 1080981565830152278) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 963886877818667092) (lf 1071957873766367264) (lf 7526974222789667537028)) (node (lf 11216124826914795126800) (lf 981883680853508148) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531270608053633044) (lf 1130534357481406472) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260681) (lf 999873890375434248) (lf 3260681) (lf 3260681))) (node (node (lf 810733704834072708) (lf 864776894657511452) (lf 7453367408067613327408) (lf 810733704834072708)) (node (lf 1564735) (lf 131948912394294) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871))) (node (node (lf 86321998758028) (lf 11543756844) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412634141899923931268) (lf 9150666030031676768320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 134701315325990) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359091) (lf 6272586620770541846548) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 963869282075574283) (lf 8191183113528157863958) (lf 11074117765)) (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1035953265735155812) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 6493884492663606050824) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 119856096591962) (lf 122052770775072) (lf 1302667)) (node (lf 3691421747) (lf 954862085505450036) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1103492968776024076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 7231889363602151653384) (lf 3227927) (lf 3227927))) (node (node (lf 5972877333) (lf 864776897476165660) (lf 7305793463174249873470) (lf 5972877333)) (node (lf 12819218590) (lf 981894675969933370) (lf 12819218590) (lf 12819218590)) (node (lf 1827033) (lf 134701180551200) (lf 1827033) (lf 1827033)) (node (lf 3227975) (lf 7231817308207136849932) (lf 3227975) (lf 3227975))) (node (node (lf 12819095703) (lf 12885426230) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 8486529204579442917448) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 1130511270421233712) (lf 16175177901) (lf 16175177901)) (node (lf 774704900767711243) (lf 81370840039444) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1140924421) (lf 116557561364538) (lf 8781541974282720559126) (lf 1140924421)) (node (lf 130303739076749) (lf 1032298) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214409) (lf 1103458883646619656) (lf 13893214409) (lf 13893214409)) (node (lf 136905708437688) (lf 8191020976244990836744) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288604689) (lf 94568469331996) (lf 882795693897973796) (lf 3288604689)) (node (lf 101716973625493) (lf 119852807700534) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1130500273425743892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293473) (lf 7231979435594699227144) (lf 3293473) (lf 3293473))) (node (node (lf 5973155849) (lf 8855392004271011168284) (lf 999906876395864132) (lf 5973155849)) (node (lf 5570617411) (lf 126450951569466) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 138003205521440) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490133) (lf 7453223273088327909388) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 14630469690) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 8486466156383682871372) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332299202606) (lf 1130525564609478712) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 11543085063) (lf 7231979442191768993812) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 1335429) (lf 14362435670) (lf 747680004065984534) (lf 1335429)) (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979607107) (lf 9150666041026793046100) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 918844284206678088) (lf 972867685371379744) (lf 42334217805837)) (node (lf 16040468655) (lf 9150485875051465343020) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 1130511267736879112) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 7453178234893030866952) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 8043555121041219354652) (lf 7969786166841337839658) (lf 1220629)) (node (lf 8120639541) (lf 981902372551442486) (lf 8120639541) (lf 8120639541)) (node (lf 16711885001) (lf 1103483073842315286) (lf 16711885001) (lf 16711885001)) (node (lf 3244337) (lf 8781623031379431981064) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 11543199788) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 963875881829974080) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 1130534359360454692) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 6272568606372032331796) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 94567328596012) (lf 7969741119849947774998) (lf 2483101701)) (node (lf 32438747504683) (lf 126458065109076) (lf 32438747504683) (lf 32438747504683)) (node (lf 182524098150412) (lf 1080981566769725526) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056371) (lf 1103512765085892696) (lf 2056371) (lf 2056371))) (node (node (lf 253969) (lf 981902375839809622) (lf 891820483057057824) (lf 253969)) (node (lf 132503030849709) (lf 7896071253637961613364) (lf 132503030849709) (lf 132503030849709)) (node (lf 117112149942421) (lf 1103466580496564236) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 7231862342004387381256) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957683957892) (lf 1080949679992520732) (lf 7231979461982978293816) (lf 7822230220957683957892)) (node (lf 69823350956063) (lf 136347898544182) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913148743045081579550) (lf 1130494776270176282) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3473723) (lf 8191020978444014092300) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 109963242962996) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 1130507971483648042) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375481) (lf 7305604288900155785236) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 9328607286) (lf 7305766419586253045782) (lf 13221798021)) (node (lf 26941055082509) (lf 14630764634) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 9150666049822886068324) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 5534689829625983565832) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 125352782102539) (lf 7453250307880231714852) (lf 1433735)) (node (lf 12148170915) (lf 8412697181293080428596) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 137998105378828) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 8191120055436793167880) (lf 3162395) (lf 3162395))) (node (node (lf 3825393673) (lf 7822320292945868685340) (lf 7969885257028256448574) (lf 3825393673)) (node (lf 4362592289) (lf 981896874993221690) (lf 4362592289) (lf 4362592289)) (node (lf 7181475939) (lf 134701985955872) (lf 7181475939) (lf 7181475939)) (node (lf 3408201) (lf 693631315408535564) (lf 3408201) (lf 3408201))) (node (node (lf 4362346525) (lf 14362001462) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 1026930674659786824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080994217999302828) (lf 1130514568956166192) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 85771235541020) (lf 7231862348601457147924) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 900799099506311300) (lf 126452897726522) (lf 1071939182069088278) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 8855247897879028072492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1974479) (lf 1103464381204840456) (lf 1974479) (lf 1974479)) (node (lf 2056429) (lf 6051207670890045292552) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 105563585773596) (lf 6789194543922755797030) (lf 11879456905)) (node (lf 1098979476296204436) (lf 136347495383094) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973401685) (lf 1130512368053829652) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 855758702970912776) (lf 3211559) (lf 3211559))) (node (node (lf 50029725442067) (lf 9150548916650155622428) (lf 972886378143219782) (lf 50029725442067)) (node (lf 14161584323) (lf 8456585274) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 138004682096672) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 7010528436916257636364) (lf 3424599) (lf 3424599))) (node (node (lf 12013887651) (lf 16643981370) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 1026932872340865100) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957436235950) (lf 1130512370872401982) (lf 131957436235950) (lf 131957436235950)) (node (lf 12080701492) (lf 855765300040679444) (lf 12080701492) (lf 12080701492)))))))
set_option maxRecDepth 524288 in
private def p38893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb418880091a3a346c6898d311a2e343c695828b011e03dc230852504b2211491140098cfe09ec0338009061a172c17389e6861b0a440478ddf1b2a35cc718825901ee118491142e78cfa172c4d889fb14b229dc16d865d061a1ccc355873b066614946cc82591bc900266ae8dbd1a8237246e280f70516023408484610a4a0022122c67f048a0b9c049922924560a9c935827b24db07e412a526ba4560a9c03882e70126091433e834f06ae0b1407281db03a608c47238d55006a10cc71b852514b649a63478a5ea4cf07a4047844d088a387471b804b06e6005a932c04d0101498e1b1834ea45748ac6dd92631bd60a749328357048a0b9c1338dcf051a023c03481db03ae391c69b921701961b343508701244e0c141a783631bf549961738d7f241e03cc65b804d2359498e9148dbb05ce024c12282570cfe0abc13d82a304aa00c49208d55011a498c93080f71afd498e15182e701260954013920f08aa485c07481db1c8d4986143806924bd48a6173824504ae09ac1388dcf1bd6023c14292290376076c0eb8e471a6e35fc90b806701ee497e9118359069d497607180dd241148fe1538356a46f48dc37e52299afe48a406f923f24ba32da91fd22901be48fa92ec2e700ae496e907807ca4931f2437e522985ce015c9079249235a32da173c2450cfe0b9c04b80d724b609fa173c24524b235fc33f82e704fe496c0eb8d3702b20544914525b848a49646bf829d06a60d8c6fd816702e248a66868cb700b6472236fc7cb0dc10b9e670824524b235fc0779229053a022c12b867d04ca09546cf801f006200d402292411aaa068c05086bd0d321b7c173835301ca076c0eb84331c8e34dc71b81090a4a0622173d2411b3e091492c863f0c560d8c6fd82f919c235fc6aa81b5034623e417381371a19496633f827d0502025c1519254a4af0a0492ac1f304a9494e3e48752a4a3032c927c6e10d4b1f2c365400983121b84372869d0d4a1b2c3b380cb00121082122c2451bf635fc92781d702b634da927c2451afe484c6fd816702e2343465b804f23fe01f2926c67d249702540cc521ba436068c0498ce0a47b0d3c1ab829d06d90916122806d01be32dc9248d7e848b48f41228deb06c60d4c922c0d1059509161128dcf048a09646cf825b19c248f46bf9245196e49261ab81d7248f056469b524580ae490e07c807ca483074c8fa523d848a08946e780d301c60a746f5825904b6367c67080571afe48f491fc16502b234349188d36a47b01f465b523b8db248e63d78702a46f1f243585235886a1082919c7cf0f6d089604b8224a43b111421751b5813246d23fcc6a90e09091633e863d0c6626dc4d587f9048a076c0e98e471aaa14e429289a91c6e471427b4245936e091434889a08fef013403e42458ff234dc1228dfb02b635fa122c3591362267c3fe82251b9e09143fb87fb0cfa26ac91583631afe37ac07b922308aa107490e8e37091210ba3fcc99f0ffa1fe433e89ab03ae48946aa818111ee06cc918c10b029148be14e8356a45b1c1406586a90da1489633e9224844b0a8c128421d843a007c112522b9afe48a60dd867d037a06fc6aa8d37012a4892913c1eb04514896089819ca4470ad4910c0cb243f1c6c3e486c8a43b19f407b82b50e421a9437a81e3033e486c0cc8d54a437067c0d081a31a1a338490cc0550169485e33e845d08b2485671591c51c6d484e06e80df06ad48464da868d136d483e068920d81a60d5a905c071054e48260f88230a40f075c0a4520580da020a901c4c1027948064d9868f136d47fe06980ff06da0d4a8fec021006a086a8fdc053233d47e607c8080a3ef18f431583a7098547d633e91f3812a06728f8c63d0c660f741ef847109e10d4631d86330b4d0d3e1a880e3069d47be155860723db03941a947378c9a0e8c26146af8d5e1cda8f2d1e50e7147ae32685110cf107ee0fd81fd0c8d19d6324851d0ce91c9e3e68726a3d3197c1e284d6a3cf46e401b47318f9e1cc28f2c7cf0e49478e24d84b4a3c3051418747b98f72189a3c4c6e90ee71f0c3b946778c9219da3a0c7890f261d023c1c76f0f9e1e0a3bfc6490ce91ab63bf85270d5a1e128efc76f0ef71f3c3bd51dd82420baa8edc2eb0dd21ca63e18728a3b30b2416080e8a3af00c4019856c815702ac0da51d5828a13628e9c63b0c5a1a0a8e8c2a1049d473e31a862d0a3619d28e6c4fb093212ca8e5c01d00660ed2273c4eb09ce04728e4c06d01fe01f28e3c2f5021e04da27ac38309e9471604c846b070610ca8e1c137006208828e0c2b7237f1bf43e4871a8e871f243a151bd80e60f7433483da8eb31d643d786d8a377036c0708036a37307d40fb8646a36f01cc23583daa36b11b421951b380e619d4332866707c546c623a80e8a35f18d432084f0a35b01b403e478b8f921e2a8d5c10b027119ee28f867aa353192433d51a780da03fc04044f5813211ac21544ef89ea18dc27751a5994e1494657519d81320df48ce51a388ca01cc1fe837b07b946860368465080a0f728cfc06d0202102c03f519d8882118c215519b88ca10141ed51998432084401b47978f9a1e5a8cbc5dd0d05465620d8528a32711ec24780e8a323046c0cb518f8c8218dc2d585a5055208c28c6c4a3094a00da2f4c5e70bd2032a8c5c1f9054208e28c4c3c507f5) (ReplayFast.packedGroup 6 0x346a173c287044e01a433e863b0c66172c17389b70b1616bc2f291c525891fc615787f0a5bf0924352c0cb0d4a1c223f8c245001218ec31987f1262e16bc98c804d00a2496411282e71b07360c96f8ccaa6331fc492dc06d24b54c5e036925b080a008403680090c7618cc04280d50b4e0f72985c46308654c262ab84f2a60701b40808405010947e622f845b08aa01b497392b519b2101402691f88fe34c0c12280830fe24c24985845b08be0222985c24501061fc4981930901ee4c2c647808f0d314c2e04b82a304a2095412b8031248249840468c82a61303dc98480970546094412a9259004e00c401a924126164c3404681591a1d4c2e33e845508b611842198e3101fa076c0745309a6164c2422d845f26264c560ac8d2aa62719f48e2931182b234a2987c67d1b8a47146e1530b811e1a82984c0f70d321a860ac8d1a8d3301a414580cb0d9a1a8438086c90d321c6c95092610b161aac9845303810601a4122828b001219f431d863326064b949858d73238a16bc6b7845f0b2a20a45358a71261a17946ae86ab24414c2e034828b0122116c06586c90d9a1a64350871b0e024c2c6ae930d812e0a8c128825724c14c2e034828b0b964a84984ca770bd60d3c1ac82baa60f19f421792e7086a00ec05153058f7a1c026c1c25f04b6360a981c06d25fe4c06080807ca5ff00740268051009e490492c8cc3036a35646768d3b034a097c47b47f183ae483c1ab80d901ce0a8c03787f11aba052400e810b00fa33d40b28c8ea5e71ef435a47f1a44a1fc469d922500de052400e810b00fa33a40b28c828fe34894037867d0292053c00e8033021601f421981b325fe1fc49798d00a5ff19f46b992f38b9627ec52c8181121d1fc633e81a102ca05a46538cab0b9613848d28982811319f465391c51945020e122828b00124bcc044808300de075c1a7835706b2036407382a31b4205249128d3f1ab606f497c867d0066042c2198cf3036636c40d085cb0fe24bf606586c925eb1a6494cc6ef03c5020e004808925e6346404181bf1ab50226044808d011e34fc6d081d325314bce07580f5191a01b497a408380123464033824525f20a2c06586cd0d421d5c6ad806725f205640a8815d191a33cc6d9806d009e020c203840d235a36bc6d680d101aa36e41b892f30b1e0f3a97dc5cb1b614be633e845b08be4bde6d891c51b5d4a0603380cb2502051a97ac0f501e232343fb8cc8a5e719f426684d50aaa36d2978c2e923ca0cca977c7cf0e714bb62c885951c514bae07a80f1243a31e2974c0e506ad4b9e33e8099238a10bc2228cd498cb163c63252e581ee03d464352e397661a345da4bab97562eb42f58bb4a5c306fc0e28d3aa5bf096466352dd96722cdc2f58b2ea5b736c42ca8e1ea50f4a1c05252d98f961afa910d221056d4b5e90e8cc8a5ab19f469f8d4d0b2a47146a5523399aa4a5466d47958c4e48cc3ca46858d0a313a969c0fd259b015c05a525f81224b3403481d7252a37240e492d324bd4b3603780eb01ea03c464792cd19954b4e0eb92951b9214940e4809100d2489412b869d019603ac07a80f1191e332c95e840525711a7612b809100d21b2c366869d0d421b843b287010456004400a920f06ae062421080d9033e10d404f80bb19954b46047806903d64a8412486ff259f1f2c38452cd809a4b2e202807ea4ff49fc38052c980d24a8294ac47125294b1e2f28c4aa58b36c465392a101ea4702961c1bd03464b0606580a3257f1b243e486bca57b024c02680b4a5772dec2f28b76a57301bc03f92b7809a013c0db521d88c6487295ac45b08be387a354c6fd0e0a1a6435486b10eb649da959c6a125631b3406552af81961b2436686990d421ac43ab9277a4ee01ea956c0cb07921b34955c7bd0ead4aa61358250a54f1c143c7875aa54b01a40358daea547079412a52a183d608aa94fcddb253b16541ba83cea43b024c33e921ca5370dd426a83cea52b19f494a5299a3ea0a8c0188254a52f0a8c12a529589d61552949c67d08b6117c948cddf238a376a912c09524494a3e8e28e24a51b352c8e28d4ca51729cc12089fca4fb49f40654cf180fa013c0288cf0a513028415a92878d7e0c363e5871c80130914004830c9557013c03e484588c603a2186d259044a0a9c038867d069e0d5c118835901ae03940dd81db03a600d40f281f1036a10cc422830d1ac2350c6678d871b7a37946ef81a30a4a097448f430d80ce4a141868aab04b2096c663430d80ce0c32942c1b50cfa332c6c18d411aba37146e4825f0346149448f484583ae035c11288451a3500261538071241200225d6cbb9176217bc5d65283941e28542f28a10a5031b5c93fc7bd0d9949f636882b924f71aa43915279a4f235440e68d0ea4f307140e48d30a4ef001c1e452758b9634aa939c08d011e3502938cd41038a346a937c04d00e201f2004c00924d549b61b6834ea4d70a9c914c07104611b963d786e495570a44047867d08b6172c55582490e121a7436580cb01ee34ec2928d78908b00c492080350cfa03940ed81d70866347468b8d0f1a5634c412c85cb0a4a2aaa004c00904891aae1208a010bde27e2173c9b1136e17bc4d740098062490401a801f0cfe0a9c049926d04f6089c33e8337069e483c1ab8359017202d407281bb03b6075c21a819f0866)) (q (ReplayFast.packedGroup 6 0x1f360ea81d3244a06ec071806510e61f346898d231a6203cc14993ab10c64ebc06586cd0f7a1c049adc0e301ae489c11492a31a35218e91281d30f9a348c1498d1301e621cc0bd819900ca0da468e835b10c64d6a3e6c075276e1f3407992e51ac11f3643981d5244a06ec07280d700ca19f49d9829326d605646768d79265a0434661819b0116067c9df87050f1e1f329dfc0e301ae489c11493bda54635729dbc1d5276e4eee0ac8d78a773118490b53b7a76621cc0ac93b713d949fe93f822ca76f0394071868b276b33ec6bf53b383a64e9a9d8c67d16520cec57b53a99ae647146b74873a75205ec0cc81d3244a01946898d2301e60a4c9d88369274a0d6c9ad8873068222729add2251a26074c691835b03aa34c49d581bb01c6032c91186c904ae1f24999871b1a360aec120860926b62d529d8d22503aa34c49d581d31a460a4c68980f302f606640dd80e501c6035c032867d275e032c36487c90d7a4ec465e803b26d63394086819b033e028c050843504ae10bc9998d2b1a36172c8ff53b1a44a344c996816519c94ebe047808b1a364eb69ca8cbca75719f422c845d1a56471469453a983a60c249d3c1591acd4e966e983091a394e8e14e9322a4ab2c3c5a7470f8f1e1c3a6c3cd871b7a025c92a53a186d20cb29cfd39f1aa94e2e0f9938aa73f0cbc6e7539d8866377a9cdc1f304f94e6614c8da0a72f1b4c1e6875d8e961d729cac09304ce09429c9c78f0dcd4afe95f80caa7231b2c065524f865e032c9278186a71f36f41978dd2a71b025c9b0538b812e0994129536b82a64daa6bbd34f1aed4e263468c60a70f19b419453858216481a9c1c32f030d4e0607980ed1ac235649668cc2a6ff4bcc360537d865e091a9bdc07110554de60478246a6ef4d4c06553718bf218ec3199370a6eb47d408681b8a6e7025433e801d00b6015c9aa537188ca16929b7c29904a91f3636886c50196116422e93071ae51cee3e6873aa6db47d40869225265233949b5c1651a254d2e036934aa6d31c3c3c786c4a6cf03ec13882caa6cb1a3c5da52cd812603ec13892cca6c701b40db92b724854d860fc82a104a94d7e0b28d3aa6bb1c3c00b878f0d4d4d6e91280e503aa180c698868b1a6d4d6614d8230a6af007402693558372066a9a9c7af0d9d4d3e9a78d1302e632029a7c16102ba321a6bbcd2f1aee0564655534981fe0da29a3c0d101ba2aaa904c29f08d233ea8ffcd3719f7185c301482b85364822041c0831b451ce636880ca8cbb351c9128d22833327ec53b81990682279a0ccc82d0cfa4d1c32e8d3b244a4c7c0e992410332344c676801d037220ac9218153190d197639c934710561974188816702e233ec9128ce91906013c8ff807c8cbb1ce44fd8a7713ce0b6c32e830f0e661f3439d833299f7343c98f8ce48e7329dc34887388ee31f343b84739a68e283c39c815b02a2351498f8cfa8e7327ec18893490e724d3c3e78a750e4a0c8c4e68151269b0b6417553479a8e359c9128d23269a4d1a9a8c2d906654d3e3468a76a69b20ac0ac8151193633f49a5c0ff15554d264fd8a772656279a9a3cd6706d2374c1b08a0ea68309546df4b0f86b22c3c9a08b7ea68b2d3c587cb0f06720d045da4b0f96720cec58753438d2e31c29a0c33d15f94cfe126870b0e121ef43e587010e3a489c950833d0b164cf615d86090bf94cee3498c70a6730b641745337a5ce380299ace0108b6382a999c09504a6094401880e323e94cc61fb804100f54cbe34a8c72a44b0744912532d812a19f408681af03354cae16d834106654ca60ac815319d949b66a085cb1a9947fe06891fea34b014498c4aada34a320a29ec1830a7a3542553caad0a722a9a113c227055e49b2993c9b7135614e44d4532588d203a297fc159191d4bde22e845925ed4af60eb8356844f0abc113808305564bfc95e932383a60d5a95ec67d1356267c0d988f70302496c99180f925794bfe11382af010611a433e89ab133e0aac98f92ff009e015499181b5030223da97fc67d1356267c11382af01060aac98f93192646060447b92ff0c054c8e6418d3b02b20d5c0eb8d0ea63f043492052ff836a1ff424380fd017149860f89320a433034406b9218a4b7496c9308cbb03423302930c1a7034633a292dcced1a76069466142e781ee330a113c22724b60b9c11282af0c5618f498c801d009a013c02992ff248206d426480f724e6089493088f7134e048c67a531980da4c02113d25b05ce08949728227003a4904939920726314c760a88c7c844f089c98e920780de481a98ec225044e490493982e725ca496c98cd261191e4a163508d5ca4c30aac143806924c2115430386030b1618248e092a0844f0b9c15592e524b60a1c1138069044a19f431f863d006200ac019931d01a203940eb81db0c0e180c219858b0c124c640e980b524e60474990931f25094c8617b821aa63f19f44d589b1244210749625319805600cc33e80e508660a1c1138069031e49cc4d589b12442107498c531d85ce4c6e1558356a6334b146e2525b85ce0aac0dd835685cf1fc4173925b037647d4086801d012a19f40cc806d26314b866b981bf1a55496e03681bb24b600740a492e0a5e30b649785319a48606e2173c9b10fe2091411282e7262d4b869708d0f037a344a98bc1bb1aba06f40df8d41244a) (q (ReplayFast.packedGroup 6 0x22c01d80cb245a1b242c585950f92352c353c6b10d4d33b62308d350be2075c0dd80e301ba035c032808d01961b3436787bd0f5e1d5c3c68d2726b633b46b38d731aba1a2c29282550a8a00c4266814c99db118469a81bb00ca023406586cd0f7a1d5c693935b0d9e1ebc3c686c90f921af42f881d701c6035c9f0868b27be14946e28251272a095c6768cd8a7c3023407180d71b7e09449ca825719da334a9efc1bb0a814f7634585250a814eb633e8dbf1b8a1a2c2928c4aa6b7039407180d700ca19f42098433006a0dbc1be82551b823684989930e9a4f118469a81bb00ca023406586cf0f5e1d1c36687bd0e021d5c36487c90d7a17c40eb80e501ae19f469391c5085e10cc21a836f06fa48749ad93d7275a33540d19306a7af02346d68cc90082068c05153ad80ca4eae2ca92a0a6b701946ad8d6f1ad64c4e2ca92769a4f06ec33e86c52626349c70053138d160cbc1af83468d8b19f43628d66a3ff172c5b74d358be2075c2f4823901c619f407980f501da34ec6b38d791afe35846619395243a3574362cd73065e172c2928b6e8be317a403b82390376038c0328d0f1a3234c404686c5275617c468d91ff1a6e0a5469a922d01ea03b49d68d1c9a6b164469a51ff80ee08e468785e91a6203940718d1927561b1404681bb00ca181c301858b262648b414391fea45b48b411545f180ee17a469893ab1a321b1411c8d0f011a06ec07280e300ca0a342f88d370c0e180c2c5822b0e0a1e3c36880cb262703d48ffc6171a3917c603b8d19051a17a469893ab0472343c33e85f11a56349e29286858b961a122f8c2391a1e02340dd80e501ae019433e91c5086634a41b7837d0b2a349c1f583c90eae1ef436680cb01e6344a2f4c07703b234640ed8d231a26039407185e906b62c3c9d88d1d23fe1b1411c8d0f011a0a4c07981bb00ca17c4382878f0da2032c20e845f262634aa2f8c29304520ce419e8a008bd301dc0ec8d190d8a08e4687808d03b6348c1498d1301e606ec07280e300ca19f42f4822b0b1617c43038d1d1a6e165469491c51a56116c06586c90d961f243e586bd0e124f5c68d832f0b9609322f8c6c50472343c0468d1301e6348c0dd8065055e0da49a291bf1a6e17c45d546c581c6035c0f281eb04aa346a2f4c06500ee07640ed8d230472343c68c8d1301e64d6c04682930376039407187050dfa1e3c3e486d10e361b149d2836905764d1430485e90c0634da362c1d900ee344c07982391a1e023468c81db1a460a4c0dd80650e0a1e3c36880cb0e021ef43a2870b0d8a039407193d71a3607ac1978347049a17cc8ff53d784720764687808d1a2603cc07180d704a24e5412b8ced19794d6e04682930376039407180d70cfa4d6c38286fd0e021e3c3e487bd0da21c6c3a280cb068a0cbc68d825504a200d412b8433056a34ac68e845b23fd01de03b8337028608e49eb81dca78b19f422d845f27514ef612b82508dcf039407186070c06162c30486e7045901de03b93a6a703172c6df4bab852a019407a80cb0d921b343e487bd0e361c0415d822b0c12178c2c58baaa37f0a1c07280e30c0e180c2c5860904561b9e8df82ba80ef038c0ac92391af21b9c9e280e5069e01dc143828d052a35846ae8d7f044a0b143014077847234ec04681bb01ca038c06b806500ee0c146b283631ac203d49c08d7f0c0e180c2c5860905761c7c3de870104564a849de53bf84aa35729c0cd6108c24c3434c8d5ca473076c6b346e782b24f741ac834f1acd1a9e1ee83e500f501de0328109247235cc2928459011a050c0dd80e501ba01d49df87050f1e1b4435386db0dce032c0a3818925ca01dc6bb84cd09aa067c6b793810806079c1ed836f002d48e60dd80e501c6035c33e91c5086635bc01a84d504aa051c6ae86d9051a48e491353dda78a0c249edc9ed27b30cec4ea53d7828601d42ab8d76a7ab095c12353b18cfa4ec419c833d16e14f4e33e8b09174a0d045a453cf81ca038c67d53cd865e0d129dad2f30e3d4d0607180d703ca07ac9a053af8aae380a676c03b19d94dce2c5860699db068c0504a939b9e4e2c6cf47cd8c0e37aa11cc7cd04724f140e980e501c6035c33e867f271a4f349b98ced08b2118422e9217261e181c30185a11c5235bc6ff8e1f0c2e10bc973921d08820da413e8ddb0906383c1ad825b07ee2a4a9b9c08f01160244665936ba43a3712676d38d04724ebc11c81d3244a06ec06b80650cfa4ed40af936b02b235946b393cf19da0a3c01d810d0196066c364819f0f921af4050825704ba4dcc6ac53b580ea03cc97280ed276a35829e8c28f050a374a9e7ccc3265a33b29dac17b0332039407180f3198648749da8d72a6e707c49b99320a79b08e40ea93baa7970394071845708b6389472393c98b42181a9e3c5cb1c614f160ac8d5aa5ef19f497b53c3852e373a9dac5cb27694f069c6867f0c12186c2d08dc31bb635bc6ff828f01ea4ede1ad82baa76705646b953af82b23572431c1591afd08e63e6817b033207540e992250376019468c8d131a4634c49c680f32756346c047828f01961b2436687c90f7a1ac43ab82391a56172c4318d368473039407180dd01ae019433e91c5086634a401a836f06fa08e4693858b24ef0fac1e448738b1608ca431c0e501c6019430385a10b1634a469a83f124ed) (ReplayFast.packedGroup 6 0x359c2f68077271a00242f8820b047249cc0dd80651afe4f1406586cd1a7635741b487bd065e2d545a787570b96179a2f6c077041600241ae8d668bcf4f1407280d700ca19f42f78d73238a10cc6b7836f06fa0f241f58d6a84634714718420b80ee0394071820b0c0600245a8823106b6382c3068e068463082c03b80e501c6180c004836916a249849c685f1047219fc2f685e71aaa373c693827b03e201dc07180dd0461179e11c8077271a49cc0dd80650bcd17b611c8077271a49cc0dd80651c16179e91185e70bda2ed2930c0e501c6180c15892612506382a930c2b113de0ac407280e30c0608e403b938d25064e7a5a8c07701ca038c105860300120da49c6926125162ee45a88bb10482373c6df868b25ed1a860ec86a0a5174e341ad928b1b7d498603b938d01ca038c1058603001217c41b482390376019433f92b506b649846a3809b034606d413e8922a56b49cc93e8bb916a22ec42f9939f1c154986072835b1c16498422d845f266d498611c8077271a49cc0dd80652441082e33f820b0c35487e95a8e2b08ae38da6ccce0503b2348a105c20b243e095c97f825904b6366292ec6c90195366603b926103b249746cc535ba43a3802930c15902ca05c465e8d1719ca348402b9260a5ff01dc105938d25ef01d46e481d925fe346a90fc67f00ee039407186070b42082c3048239271a49cc0dd8065243e09f490e92f71b92370c6e281db08ae17c491052f78cfe01dc9c6921f04fa487407280e30c0e16841058609047249cc0dd8065050a4d6c0ed921725ee0d6c6a58d4d08ae49f29adc07701ca038c30385a104724e3493981bb00ca3894718845724414bde142867f00ee4e3490f827d243a039407186070b42082c304823924e606ec032867d06d2485c1ad832f24fa0ae45a48b4f0e3e1c7420e87bd0f9638d470f86b50e120fc4123800500f5487e105822706d2485c1ad89a0a42f38140ec8e2982b2348a693c35b065e2a22105c077271a08e407280e301ae19f433f820b08c2116422e928d242e4c3c30385a11c3e38a4217921d233a4b9c24181b504fa383c0d1825b07ee246a105c609047201dc9c692730376019410585f124ba17a22f8d3d1051236fa2f4c0cb24421b243e4871b276e36fc12c8d8a841701dc11c938d24e606ec032834f06b2082c142921f0195082e03b81d7271a1a8203bc2390376039407180650bd217c40eb820b0c06182469380771a7e356c6d48db525ee023407980cb0d921f2438d935b276e368a9adc0e501c633ec105407781c6082c2f480d700ca01dc9ad8d7901e64f3c6f2835b237e07940f582551b914d6e69380e501c6082c303858b047206ec06b80650cfa4d6c69d80f3251a4ea412a803503ca10cc91680911a994ea69398d4103d648b2946c67d08b21174946535b9a4e0394071820b0c0e162c30181bb00ca19f4046935b277e4f7c916845908ba4ea29efc0f50c2e35829dfc0e301ae07940f593bea6b7023403b8d2701ca038c10586070b16180c0dd80d700ca19f431d863301e616ac1df91c526b6079400881eb04aa4c3c22c852501961b2c36686cf0f961ef43d786e10e021e340c6822d068215029adc609245a08ac22c86fd0f92185c38d93b71bbd487e90f82ba80ef349c07280e30416181c2c585f103ae17a403b81bb00ca19746b393411c0a0234079922d251f19f422c845d1c0234d68e28dfe9a4f0394071820b0c0617c40eb8d2705260a1c30b8dd29a4f0394071820b0c0617c40eb8da90512185c6d1420b8be2075c1058bab97560a5414b8da8975736ec1498e0a841734d42f881d70bd208e40dd80e301ae01945d58dbb1aaa35fc7058e47242e023406586c90f921ac437c8d271b9e095412881e503e6095c6cf803f245a01ec10585b51c95349e11c8d55011a06ec032921701961b2c3e587090dc2039406880d70cfa0cbc0f5824704ae486c0c3818b0006149471b842f086a4b0c676d21d19c12eae69a85f103ae17a411c867d175636d47028d5119da37241978d2708b6117c93bd28f1c61349e6768dc903d608e46a8808d0376039406b80650cfa032c36586cd0f961ef43848757049a172c71891c5086638941b7837d0b2a49dc70b4ced8472354404681bb01ca038c06e80d700ca19f412a803503ca07cc2198d991c6200fc22d922d0196162c2ca86c91c4a1f243534bab9a6a17c40eb81bb00ca19f42308ced06d2349c9ef808d01961b343de875726b62eac6ad8da91b62368c34593e09b0f0d6c5d24bab9756075c1b480e301ae19f40f281e7268209546c3868b1aba37149f0c35b0a4a2e925d5c4610376019404680cb0d9e1ebc3c686c90f921c6c0eb8369245a16549f1868b27c22eac6b9852527614f8e2c584610376039407180dd01ae38046ff8dbf1ba6149412a8251006a095c1f182b7099a17ac2a253e18d162eac1ad93e127612eae04684610cfa2e945d593e18a4a377a9efc5f103ae0da423082390376038c06b8d3f1a8e34ec6a18d410d160d6c12a889d03ca2eaa693c5f103ae33b41b48461047206ec0478d271a7e351c69d8d4303d60d6c5d54ced88c234d411c81bb01ca035c032867d19da066469f93df24e6350493680cb0b96471421986cd25aa352c1b7837d0f7a35243ab9276a7bf08e40dd80e501c6037406b806504aa4e5401a81e51982)))) (q (q (ReplayFast.packedGroup 6 0xec21a92c305060a2406086029ab311a431d8633012e4d8415282398b56181a105c6cd25e601ea03bc0e301ca08e410580f501da01dc6a18cc1243a33ec9cb48638c064f2430b8dda9057391c26a8d368d8b487466d46a19c0a334c292935a8bdb3724665852526d5030630b8dbc80ef082c07a80f31ac235f410580f301da330c90e8d7300ee4e346ae85ed1afe172c33e8d6701820cbc1b98b6f1ad610642268b628183082c07980ed198648746b98077271a35742f68d7f0b9603d46b080c1047249cc06e8d670d8a0cbc6bc81d91a260424350882b1ab11a86032803f03d24d7412645ed841603cc07280e327be180a105c07704720394071867d2786082c6a591c527924e5a211cd371c160424125c32f0319082e12593c3047201dc9c692730376039407180650cfa17b40ed81d9084635941059275238a1a8490d86e10f961b2c43180caa43706240c58109065e348a105cd650bda07640ed824b2786039433e9283041648648e28863a6224cd41978b7116de17cc43152199ade487c0d192e684174a0c6b280e301ca01dc9e185ed03b6108c0ec824b041608e49c6927303760344032867d01961b2c3e586e10e121d9490d9219238a4f1c084818d065e4e9a9e3cd231a564e0e3e692f6a43337fc1979218a5071a842f64d6581c6039403b85ed279249d22f6d3c300ee4e3407280e3250617b421181d71ac917b6941807704164f0c9e5824b04724e3493981bb00ca032c9c1926303ae17b29c1c6cf0f5e1e3436587cb0eca1c243709273037619f49e3818b0312004c9c1832f1bfe382c8e292f71c014e0e36787af0f1a4e0a9e3c1bb01a2035c33e819f2706486c9e38dff1ace47140d081a31c0233f466985cb00aa109421a80b6a78f19f4197921916e22dbc8e2939d8d164f1a90dcd7f1c16486c1978257031a004412353839b7e37249f08dce8da71b4c0654bb5865e2ed298acd310a4a34aa933ce470a4a4852125d3c300ee0394071867d273a076c0ec8423049649d48e293c92622056493353119a6e116c695527583b24c4290bd38d1b864f249e7442388460a3c1488dff2792382a211d38d1b7e370c9e4928a8497092c9ce81d903b64f0c11c8077271a49cc0dd80e501c6019433e80cb0d961f2c3708709084647149e486a1242e061c0088109049a49d469b5217a73a1a840ed8537065e485c6b346a180ee4e343508d5c884734a46e18dff02124e0a125d39d03b2108c9f4824b24cf4f146bf424b80ee4e349e193cf041608e493980e501a201940d1824b08b64b9c98a424b834603240bf8181242a486c670841d082a095c1388b630496367c933870b27ab1ef434f53cfa61e116c6e74423a73a07640ed8077271a4fa42119285a5164f8a211d39d03b24fa40c0819f2786082c11c8077271a49cc0dd80d101ae019433e80cb0d961f2c37087090eca4a1490c91c5279e35fc91c8d730f9a172c211824b086a027c12b80bb19854f3e0c0819f03b2082c11c8077271a49cc0d081a302b2339465e92cd27a948660cf8d6f0342068c67f8cd5259a48649e78d90a50b01dc9c69284a73b4e749f593bba77634c29f5d39d0cfa149498891c5262a35ca988d3c326214fa603b93c301ca038c9e49311a62235ba9cec07704164f0c9e5938d27ca08e493981bb00ca19f40eb93e7065e0a3c06593e90d961f2c37087092506061c0088247049a095c9ce8e251c8e47149e3539d847201dc9c692730376019406586cf0f5e1d1c9e1820b01a2038c29292150d164e741a353cb81ca038c33e8cfb277238949e58230a7d3067c03b938d27864f940eb93e7051e0cbc11c92730376019433e80cb0d961b3c3e587af0e121d1c94193e91c4a391c6bc91c50342068c7188d0719b6172c90c825704954fa69f3828f065e19f429292150d160d1c0ef8d6f238a1b1290ac67d24294f9e33e8dff1c0a47142928e00a7cb4c3c2928dc8a7c736fc1488e0a9acb091414892848bdb35940ac85eca7c31a2c2a053dd886a10ba9eacd1b197a345c90c93cf83d24f529e1d28300ee0efc07180dd0c7618cc9dfc5a5046d4e761ac82caa72f01dc9c68239266f06649368d54a5ff3364670852525ef172c21352b5a7ba3722350c077271a1a82957c67d0d1614944c3528b851e4f0a439c6cd0f7a1d5c1b7803500ca0fac43983c8a48f491c6bf5283a79e082a930c4331b8935f693181d71acb35940af8d129a4348e46bc45ed82e23482105c20b0bda374c0eb8d6102b234722f6c077271a082c6de82391a86039407180d70cfa0cbc2f692931bd6180c9e48de91bb60fc422b8ddf085e48746b08483036a333c4a2c1a3128917b603b938d041636f411c8d43065e0394071867d0bda376c8e28ddf279237ac5dac5cb0d0e2dfa3e6c28f065e004c00a818d083e09322f6c23900ee4e34939820b1b7a0a3c0dd806501961b343de875701ca035c33e8de907e217b41e4836f06ea4e722f6c0e501c6162c2c787cc8bcf0fc45a8420b8bda0a2407280e30bce180c33f80770c0e16842c5820b04724e3493981bb01ae19f469d8d5d1afa35bc19783f116a2115c6b9842f243a120c13e8cc304b62a2a5a8c065255d17b62f3807701ca038c30385a10b16082c11c938d24e606ec03292391aba359c6be8d6f1af20a140eb83f108ba344c06584d5272d179e10580770012) (q (ReplayFast.packedGroup 6 0x2941cc8d830e8b15bc10f40a78696026433e853b01ce10cc01a82830e8a0a6412980a727bf48749ef40a784ae0614319867d0696471431d85af013210cc1be842f27720724046806501961b243e486b110e61a2c90e80a716fe2dec2f184871705029e046806501961b243e486bd013219f421784350302029c9838cc9199e1654442487380ca38ac70e804107d601ea3a2c1851b9e1d1407685ec8a770d2c04c81852772072404680650cfa211429d8071271a4f9494580cb233a118c6e08873086508de0388236908b026403b80eb01da17b412a8027108914ee0c28337175619f41a5809927720724046806501961b243e486bd0a761d149aec255006a4c2a99fc03b01491d163458185277202340e483371756019406586c90f921af4319867d0696471431d85af01324f946d0859516f606042f6846300764f74051453b8132023433e8dcf04a2095412b803503e610c46cf8435088a00fc0528ce0869714940c293b90392023471b853b26ba37141a58e01054e0a749f6933e869714949ae8dc50a760a0c0c28e37277207240468065065e1a2c1a5829b1bbe03d406586cf0f5e1d1c1ae8346869706142928e370d164d746e2832f0a760a0c06f81c900ee36c435381eb06960c2498a814f0292138c0858e2f02da34021a5c06506961d143de870104514fbe2928db10d160cbc0e486cf0f5e1d1c3c6834b06124c542a193e9899a053a9aec185277202340e4853b0506019429282991bbe03d406c93611b6238dc1518e010d1622142c88e34910b032c368878f0f62183c2fb453b830a149471b80770a764fa49f58dc5065e1a2c443888501d2040c9ae53e9830a149471b853b1b8a0a449dc81c9011a01949f480cb27db03cc6b953e9830a149429d8dc500ee4fa49f5c3571c014fa6368878f0f621b3c3d787471c6e0a449dc81c9065e1a2c1a3835927d2377c1ad8d72a7d3119470f80d51c6e0b4c30485f71c8b163c71a46a79c6e18ec3198e448a7706142928e372772072404693e90a761a9a9f4c0f501da377c9ca8cd8a67f36c434c8dde9c8b16bc96d8b7a8d4f019404b936104aa36c4013803503ca07cc14a8d95019600fc364922d0f92162c35392da8a77038406d81850a4a38dc9dc81c9011a01dc032936104aa36c401881e5052a032c36687bd0e0208a40a48357262a0c247004185811a01dc032867d030a14ec7228099238a11bc6b584331c4a37241be8e1700820fac90e8cdb01da49d4141829f055237946da825b03d6091c03d92f30e1549d604c846f0cfa10cc01492750c05391629d8185011a0194718846927d20a0c14f82a905560a946f28db51c0a372407a81eb038e4fac7128e45083a4cfc5bf4e4580ca032c91686c90b161f248d186b11c2e4cc472253eb88ae48b42c98e44a7d311a429d8e31030a023403b86030c2e37946be8e451b921c8c14280f50c0e162c03293e31c4a4f246da81eb254248b4380841d0f7a1c2c12653e381ea115c2f353a7a74e1b229b5c71b26d51c8e0de8d788d6b01dc1ab453b811a07243918283053e0aa4155853b27ce374c6d493c31c0d14ee39182a505520a7c14180e701b214940e48185011a19f435a91c5085e4874220843306de082c9ef848700ca17f42c592b31b5e14ec6ed52b380ca117495993caa7bf03d40768ccea79701943ab870107920fac9508dac841714940e4808d00ca17b49878dc101da00ec22e820a8d6b0a94154829f0506039c0328dc51bbe36c407a853b0c1217ec71a93c31c3e468c708804107ee01ec35a87bd0e3e4daa9e1c0f508ba164c2f3453b83d617f42c5822b245a1c0429d87bd17061c2c3a2824705620d1a105c3eb0416032a9ddc3eb16a14e9e3e485fd0e364e5e304936b86ba0aea391c5250392023403b806526d611a430186070c12185c2c58d7d107e38046e28ddf06a603d4142835905761c7c39187bd0f1e1c0436892a1019636c422e93c91c3d20fe33e883ea6d714940c280770cfa11a430186070c2e162c6be936b101620fe04c8433005249d2405c07708d2180c30b8d7d26ba20fc40580e8907f377c33f883ea6d714940e4808d261e17b40608dcd08ba03b414485e69afb025c12a80271af920fe0498cd904fa096c41f535d9bbe371419b867f01fa35cc1b4935b99b209f4941c25b1a4d49d633e809924ea10ba6bec67f012e094412a80e903e635f235fc3c7048713340a54185830a4eec0c08183011a019412186bf05060a7c15582a50d4236fc9478dd301da00ec12d9261a57e028235fc46900ee19f430186bf013210bc219848b243700a40744d6584b2089a35fc525030a4ecc98a42438a4a19f41978d65004e008c01480df01c20954930418580ee01bc0c2824326363812121c0770cfe0cbc6e48097054a094412a81f308d2486a0c2c06f00ee35940c2931b27cd06160378d650a4a06140c08183011a01dc032867d077e1174941846926361a8470080ed007602642178433086a0dbc05186c10d7e1ef43e5869f0d96005c12180caa50701bc03b867d08d235646e28dbf013210bc155860324eb122c0744d658a4a01dc33f832f1aca4f9404b82a504a209540f98d6b1c3e119490dc60301d2185c6bec0fd050135ae04b82a504aa00d433e846f08653596197845d077e149404680650cfa11a46ac8dc51aba17b404c842f01e6) (ReplayFast.packedGroup 6 0x36462388cc7820603a21a3c6cb0f961a6c36487c90d7a02340328d9119aa00fc1a340a7811a019406586cb0f961a6c36487c90d7a331c01f88451b6233241ba80a6908b01944224cc78d961f2c34d86c90f921af404680651b2a331c1ba803b014f029c05053d7852e02340e3806501961b343de875700ee19f46e28da127be370c94a847127ae346a9efc07700ca19f41ba93dd8b2a0f3c266924788ce1552549c083018201dc71b8a93243e4a549234a939b9e025c9b08dbb066e2eac0e3808d00ee019433e80cb0d921b343e487bd0d621d5c5498e2b252a11c469b93d78aaa042418493cb899a4a02549c37515264b5e1f792a98aae3902549c09700ee019433e83c700f6133401d803f0aaa33846cf80e725511c8e36687bd0e02373c04b93611b760cdc5d5807700ca2a4c14c81e704aa08a401380310612052469b40c1838e0234032847525ae4e3415493c90c06370c9b987230eae1ef436680cb0512030296bc67d00ee11d42aa86a1267e4b5c9b9929509be4c4c9cacdc702c2346a9b9c6c51ab2370a362c3bf08ae1b1299fc2890526368a96bc0770d4211d40e3808d00ca032c36687bd0eae1c04391933f1b864b5c9b5c2a526e54cfe33e84750aaa13340e3808d252a4c4c6d0834b1a354c4e1528d7ca5af01946d78dc3012e0a9412a81e504551c8e33e807708ea155426680650e460dd41e783c70b160fbc30382a51c2f155c6e34723877e1b166ac8dc48d4311d434cc29f19f50d2e084818586124a02041c67d030a020c1a591c51c4a1a8436285ed1c0a1c8c72386990522117c046806503d621162ca922c8bdb1b1404681c7065e17b2362c0ed0d8917b672382910cfa4714712845f0132019406586c90f921af42f68de5243a118c7058cda8bdb19f48e28e171c8e389422f829100ca032c36687bd0eae1c042f6884490ff0a6c10548459c8e0a44712845f00ee019431d86331b6a16bc0f58595045e21fc1e68309099a053c69846a1830a020c723867d06964714712845f013202346e493611b6a0a542ca88450d4238140e392d6908b020c6e4834b01ea211414c8de4a5af385c33e91c516a2389270bc67d238a38941f5919d1c2d0d2e041834b01e635e2959c58f16ed486e6da8e470c7618cc71285af13f716545bb453d85324e521a5c1850106391c718845b069638143508dc90b9614f434ccdb50012498c6fb81711af114f60c280831c8e1a846e4808d02f61d3c6f28a770d3214f44fd474f80ee48ba350c07708330a8c1ab434b830a020c723834b271a2ed46e4434b830a020c723845b011a071c032829701961b2c3e587091b6a0d2c6e485cb065e07ac126434b81060614723845b011a071c032829701960d2c6f2860f052e032c36487c926d50d2e04b86cb0f961a6c36487c90d7a020c046806505324e54128825519b6095c0f2803b068f4cfc0508419014f05fc00b4083830a01dc1a580a701060d1c3a780ed0d420a9c10580088e9f029c0c2834b01060d1c1cc829101324ee40e4808d00ca19f406586c90f921af43a780091ba6486c3504e0b84b6382a3a7c34b010617b614d85ec868f0724046832f0e9e0a6c9ef80990cfa1d3c073843306fa0dbc01a829b051e08ec8e293b900ca19fc06592b30d9a1b3c368868b0f7a1ebc3c787570e8e1ec41a3921d04fa2a4498985f725ae0ac46ed531380e2162c11a52d780ca17dc1e482b107d6375a3a7c74f01da4f2c676474f851e01c411d867d238a02649dc807700ca19fc06586cf0f5e1d1c2f692b30d160d1c90e919d08c61d3c13e842f01d22e0c54884850562375c5ae83eb1bb54ace9dc828f00ca032c36487c90d7a37ac04c867d19da486e12d84631c174f7499f46b5807e01ea041c0a70696061435a8e0b010603b4350829d27bd020e0c2834b014e1ad47058399013219f4073843306fa0dbc14191c527720724046806501961b343de875725ae0a7490d92b30b2a020a96bc185073201949f38da9262637f2705c0990cfa039c219837d06de0a0c31991c50c7616bc9dc81c9011a01941978e0b019603b49738ced0d162dec2ca92d69c17382c9e5c68b14014eee6d7935d8b1e36e2705c6cd0f7a1d5c9dc80651c56387450083eb0a720f1a35ac34b00ee1ad410593de8d6b029c0c286b507320a4433e834b238a02649dc81c9011a019406586c90d9a1f243de86bd1c16486c90e919d08c610bc219843506de4f2c2ca93d71ab5486e1cc8dff1b5e1a646ed4e0b8bda0d2a105c0990cfa082a35ac1850c6619f41a591c50c7616bc05381c9011a01dc19786b50d162dec5bf85e317061d3e231883e8d6b1ad40768cec8d6b36ec0f5828f0cfa471404c93b900ca032c36486cb0f921f2c3588709048e17b46f5887304b60df46708447086117b633e809900ee082e2318103243610ca053c077014e082c9c6923f1b7d082e0c280a707320d2c04c93b90392023433e820b0bda039c14182a3053210cc9f38da91ba60df42ca80f5277637f22f6c20b0696026433e935c8a7717942f592bb030226221ccc2451c15082e0538dbf0d6a06146e78da1052a0d2c04c867d01ce10cc1be820a814f0d2c04c81852772072404680650cfa19fc29d80e7050610bc2198435006a00841b7837d014e4e3414d93e51b8236f402083eb01ea17b4065809b0d9209f43e486bd0e9e))) (q (ReplayFast.packedGroup 6 0x25361df863b0c6605fc2d78d731afe356c2e589fa9103357429e8cc282ff18ec3198dc6814f020c03b867d0cfe029c11d832f1102104c04c91c508da10bc0bf8b5b129a21fc6ed92e7161e4e5c04d825b242a17cc13e8a90929b026433e808308da10cc8e28077005208ec0bd867f129a39146ed92e70136096c13e8d6f036a068c48c494d813219f4236842f238a104c0bd863b0c6648542d792e70136121c90c81b5129a14ec4a84b5b82fe020c03b8881014e0cbc22f8ced128a2a2e1549274928b026433e846d08660df40148077085e0cbc11d83370cfe391490e8557090e120413e8369128a36cc5ad8a8b05622d026d9c3ef07d638524a2c17b036a375c6678d6107d62512676c0990cfa020c236843306fa10bc0bd8e1d088a33b41f584811afe06d44a2417f8cfa020c03b888108da1554266809908660df41b7842f086a4714053828f038e023403280cb0d921b343e487bd0d7a1d5c6d98e0f008205fc35a887f1bb64b9c12d80a482ff220404c867d010611b4219837d238a01dc1b78555099a029c147808d038e019406586c90f921b343de87571b66383c02086cb0f961a6c35e81eb002e05fc9834db380ca0f1c1f783eb0aae3852440c08300ee19f46d984550aaa38bc4408e1f252a137c9548d2aa7670aa49e448818106029c6d98e2f08aa0cbc22d8415083a2d8c4408b0f25154b5e26f8d76961f0aa496b48819106220403b8455161e39148f88dbb06122bf2587c337161e0da45a75397866e376c6b7836926c30d6c5a752d7890e180a722c63b0c660a7c3038d910b5538be22b85571ae605cc7174db3814e020c03b867d1b6639145da8e1f252a11c4695855509be4aa60b08e2e9c8b36cc053828f011a071c03280cb0d921f2438d8337010601dc33e8e3d0aaa133494592a90d6a39141a58e1f252a34aa954c2a90c06181c67d93c0a51719f403b8e3d0aaa38ac8f884df02c2390267dc29b19f5391633e808300ee38f42aa84cd014e0a3c04681c700ca032c36687bd0e021b2c3e58709065e0cdc35a81eb049a106c1a591f11c8a4a1c2fe848706d22d945a1833d244d4a1e032858b2459391614f8e44a3e338ac94a8d368697071c046834a9c8b38f403b8cfb1c5601cc94a8d911a6e0c2442f4e3d88e211d47154db3814e0a3c04681c700ca032c36687bd0eae020c03b867d1b662ed46e08555099a385c72283cc9c2f0fbc2ab8e2e9b83119c0414db3814e0cbc6e08db31c6e0aa44054db3814e0a3c04681c700ca032c36687bd0eae1b2c3e587090dc2020c03b867d0f9a385c07382a91b6615526e0cdc1014e0a3c04681c700ca032c36687bd0e021b243e4871b010638f471b8db11bbe11d4950858b272e17f271ec0a7051e02340e3806501961b343de87570d961f2c38486e1010601dc33e87cd08ce155426683c707e20fbc2ab8e3c9b83029c1978dc10536385c4058e369c2f029c147808d038e019406586cd0f7a1d5c36587cb0e121b8404187cd06b937061df80830c7618cc6e08e3708ea371e14f82389b83029c147808d038e019406586cd0f7a1d5c36587cb0e121b8404180770cfa1f34233835d0aaa0a7c6d9c4cd25ae0f1a6d6c3ef1c810d7603b80650cfa119c2aa84cd078e0f3c1f7858b0c0e4aa2053c1c70106023433e80a7082602648e2846d085e10cc21a803506fa0d745498d6b04aa094c14c82571b5a48546ed8e0f00824b9c94393de9b5b19f48e2845f1c3a33b4439804126fe0292549c0990cfa11b4219837d00ee10bc209833702f64c3c6e0845f07d6373c90e92750902332c0da829f1aba0da40d18dbd06b6254a1aec67d00ee11b42aa84cd013210cc1be836f005200d48e2833700ca0d749b08d6b04aa2eac14c80cb0d921b343e487bd0d621d5c4398a9327d236ba549c065078e0f3c1f585951b590d7633e807708da0264219836f08260194987835d0eae1ef436680cb050649d494540a7810601dc0608a93014e487c22d929527664c42053ca93052e071c041808d00ee019433e80cb0d9a1ef43ab80a7271a37144428dc3252a11c468d855509be05846e34885a71a0dd4233835d80ee019433e8555099a0f1c1f78e16814f2a4c14b81c701064f5c05393dd0106071c046835d0d6b01dc33e8daf252a11c468c855509be05846d9435d812e0a5c03280cb0d921f2438d80770cfa0d7406f80e70aaa4fa494a84df27da1ad41298257056a0adc58785e30bca221235ac6cd0f7a1c0436487c90d62019401a81e503e608ac114858b061247c468b83e50d694fb66f181611a394fa604b86cd0f7a1c0436487c90e360a5c03b80651bb64f7c12b8253006207941148309029234a29efc297056a0d6c6b7435d812e01dc128825706ba11c46be435d8d921f2438d82971bb60d7415a53dd812e0a5c04681c700ca032c36687bd0e021d5c03b83bf27ba36c496d822b045a079400a830904aa0f3c69580df27d14f76046806501961b343de875700ee19f41ba83470df2039c2aa84cd078e0fbc901c5571b651be604b86cb0f961a6c36487c90df21ac4046806504a2095412b801f006207940f98d81007e005c104807b020e0b941f783eb19e636cc9018dac868f0dd403280cb0d9a1ef43ab80770cfa4f72053c097011a0194065808300ee0a649c5853d04a2095412b802703ca029c6c883471c3d) (q (ReplayFast.packedGroup 6 0x20c046807700ca383c34c928501961b2c36687cb0f7a1d943ab8e230e46092c2f6887f110a385c1ba8aa906b91c8e046806504624e3414d8e0f0d324a140658071010601dc33e8723198f0cbc43e8cc69c1f08c49c6808d00ca383c2349285019638942338e049c4b1b2c3e5876508d208c49c684670bd9383e118829b271a020c046807700ca11a494280cb0d961f2c3b28e0f1c4736fc1cc820b15523802707c08d00ca032c041867d27d61c8e36787af0f1a020c9f087229b5b23347004d3585364e34038808300ee19f467d8555251621fc69a832f16de21f42e58d911c3d34d66e184eb09be4e5267dc67d1c4a372472391c5065e47fc718424b8d9a1ef43ab86cb0f961d943708231271a020c046807700ca19f42f68555099a21fc1e388850026092a2f6c083011a391c6e485ed1c622aa61ba92f69237071c90148858d9a1ef43ab938d110a3712467c1c703923812118c077245e08c2350d27f01951a1614692268463020c03b867d0462040c34284550d324cd43e68d348d0b08c4081808300ee1a147028d6708ce1a643e68dff252a38a2342c2310206020c03b867d03921a8434c83990f9a37fc03991c51c02233407482990d09233633e80972702234a3e6c3991b5219f431d8633077e16542d788cd119e311c5b68c4b01d2179414c8c491b7e0afc1208aa88d4308c46d4808d00ca118c23284691c0237fc5d5839906ea165406586cd0f7a1d5c1e483f11c0d08c604180770cfa1f3411886a112362d5c8e2929526224a2c97c8309165217cc5934b578cfa1154041817b243e0264217921d233a155c24081b51c1e486471183f512c5246e33e845500ee020c0bd83bf08be487c04c842f041646742ab8481053236cc9cf8b568463115433e891b2772391c22f845b04624e5a48dc4550d311f363e68467038e023403280770d422eac06586cd0f7a1d5c0be8e15123505f633e80770aaa1334032928b0aae36b40be48d5858a09423e6c08300ee19f467d86990f9a36d46dd868b02062dc446a88d701d20cbc9cc47cd838e02340328cfb0d322eac06586cf0f5e1e34041867d25460efc8e287cd27e20cbc5b7939d16e14fc6039807727e237249f9c10327914fc60e3808327c14c1e0d192ae8f9b071c046806501961b2c3e587650e121b84041867d0e464854081832f03d61f34210887d0316091c21a809f033e095c05d8ce0a547020c03b867d0c7618cc2d7939727e216544668c4716da312c197868b0bca37249838c4899f711a45d592a308ca33ea951c0830cfa18ec31983bf0b5e4a8c6da8dbb26bb1a2c9ae8c4aa547071c046806501961b343de870101ce036c041867d27e616545b68c4b065e0d043458dc9254608ba9f9c1c7011a019406593f1810619f4723872327d70cbc9f4c68916e14f7e3aa93dd8f961d929e4c097053203a29e0c099085d4e5e33e863b0c66389471585af0d16312c5b88c4f11aa178c1978c531b864c1e14c8e44a57b019406586c90f921ac403d80052459391604b82511b830b1c07446858d0a36fa2a2c68b0a8933ee041867d1c4a38ac3458a5e93f3368429e8cc8929b36ec2c98e4a82fb0efc1e383cd06de0dd495d92db1c6d029e669853d1b7d020e03b8083014e05f407580f301ea03b46b38d6119860a7404984671c8905f60be808300ee246e03a855712364a546bb491b9ade05cc711483f87320aac03a8557257a35da0bec0831b82029c0be883f123600249d781731acd246e03b80a7011a0aa4303894d0b1649d4901931b1ba64f4470393e31c0120fe0be83bf1b82029c041808d00ca18ec319883f073216bc22f8e1505161d5c3de86cd019606f40c18d5b0b2a27e241fc3bf010601dc6e080a7047233ec22b891b07de385c9d782ab107e180a48dcdc1077e05f411c8cfb08ae19f4053817b0cfe2d8c06c82ab054a374c7008dbf243a10bc669827d036a359c24081a304b6246a5b1c3bf16c508e631d8633050608e267dc3bf01063704053863b0c6633ec1f793af055608e267dc3bf010619f403b8dc10aaa1334046806519f6032c36486cd0f921ef43588757078e001c03d4cfb814e06f45b182ab1acd2d8e31d8633047105f61df867d010601dc6e08555014e0234032817d10fe0a6c67d8399243e2534148920301962d8c9f55203837a0d5c6b34b6386ea0a6c03884cd00ee019436687bd0eae0f3c2c58233005a040c587494da71a2d8a0bec3bf1b82029c041808d00ee01940bf839908be480c70a87570f7a1b3406581bd02fa35cc6b38753853a082a0bec0a7077e37040bf839908be023403b920300ca020c70a87570f7a1b34065817d030606f43a987c90d7a05ec209894d1102026c01d80a3083606d44a54e1588be0efc33e80770aaa13340328e1506de0dd495d92db1c2e0f3295dc67d25530264219520385060a4414a8bab1b42025c0818e45a42603a270ac45f0cfa01dc2aa84cd00ca0f1c1e783ef0b2a480a5beca6d14e617bc53d4b7996ca2dfc2f58b7c96cb4aec5bc428b85160a546d14b6386ae36fa5adcb6316ca17bc5b040a7810601dc05380eb01e603d40768d6111020cbc661809316b6119c58792e71ae635bc6ad8073252a39146898d7f1b8f0c24676c5cb15f92d6e05380f301da330c04980f51ac2220419780eb00ee3704587921d12992c3e038829b01d1) (ReplayFast.packedGroup 6 0x343402d8d9e8bcf000c9c68dbf084708c411cc08302fb4ec41b493d2800f36b40468065048608c4001938d0be2032c36587cb0e121b84154800702fa11a430393b30b1637fc2f38e0682fb0aa40388083011a01dc33e832f10fa0634008824704b611a493a860701d2202c2c580fd19be4ecc9f18cd4800f0aa49c684690c0e4ecc2c58dc30bce3732001cdad0486020c04680650cfa08e45d580cb0d921b2c36687c90f961ef438d86e10e121d94380817d0006001c6ff8da90732471470092a125ee162c1b991a31bf9001e041823b1c1e2eac6d6808d0cfa0cbc5b7818d0022091c12d92e7000e4bec6dd40079b5a0234041832f031a041433e887b16e201dc03292a1000e0524211400382fa36b4046806504722eac06586cf0f5e1e3436487c90d62020c0018dff110a01cc1a891a31bfa010403d83e507ea0f8470184cd09be14fc702400382fa08e411880830cfe000c6dd86b50d3236d2001c17d1b5a023403282391756032c36487c90e36090c041867d198e025c4398c4d01be039c2c5800314be001e33e85ef0bd62dbc19d82ba8007090c046806501961b243e486b1242a38ac00191a300f638741f283f507c2001c7204cc782fa08e41218231010619f46e7930f08264f5c67d868b06d2361c6ae4c4d812e032c36487c90e3648b40f293b104a6312612b82b490e7025c624824282fb36b4046806504722eac06586cd0f7a1c0436587cb0e121b8436487c90d62090c1df817d10e60cbc6d493ab073121ce319863b0b5e020c046867d16de2dc443e818d03162db40088107033e17bc1238d0d10e6095c12d805d19c2235e07e80b482fb18cc11c863b077e16bc5d58dad0486020c04680650cfa05f46d48dbf0732025c2ca8c47245a312c0f285e50df3094c12b922082fb020c11c86330c760efc2d78dad011a01945d580cb0d9a1ef43ab867d02fa36ec6d086f91c2a4d746da46f981ce118c37c83751b6105f604182391b5a02340328bab01961b243e4871b0486235c66386330c760efc2d780830cfa05f42ca8c4d11a505f6046806501961b343de8757048605f472393c31c95235e11c86330c760efc2d78dad011a01945d580cb0d961f2c3b2824301b6039c233846311ae3126624825091af373c2f68595275908e66d68231011a019411c88d727a2032c36487c90d6234d46ff8da903d64a1c8d18dfd2662381a69ac08d00ca032c36587cb0e121b842348243010619f41978b7110fa06340c58011033e091c12b825b04b2375c03280cb0d9a1ef438086c90f921c6c9139287067a4cf246bc469046201dc46b93131b7d235e6d6823908d2090c118808d00ca0a2406586c90f921c6c69a930f1b42235c1f28ddb0c124edc6ae4ddb811a019406586cb0f961d9423480830c0617f40699287092a005491a4dad838e06f46b34239847208c49e8824301060234032867d01961b2c3e586e10e1236b46d4832f10fa06340c58011033e091c12b825b04b2375e66492d31b0136b636687bd0e021b243e4871b08d20194950858b0b2617f430482bb2762381a11cc3bf048611a46ac82391b7e071c46b83f11b99312612b8e16848708c404180770cfa090c6248deb1b5a376c71484651afa38946de4d7d854635f26d6c0091b4637ac33e863b0c660efc2ca85af14ad3126121886380ee4c6a121c231010602340328dd3038e218c6f5829701961b2c3e586e10e121d941218ddb1c5231249c693831b7931262328dd31bd6020c33f8dad1bca1a66345861b0cfa313c31d863318a6178c2d38c4a848708c46e981c7011a01944318deb052e032c36687bd0eae1b2c3e58765010631249c68dbd04861a641f785ed0aae378a624cdeb1892119c70a48638462374c0e384691bae4e3415488631b7a090c1f88de89baf08c42348dd3038e020c046807700ca19f499f80cb0d961f2c3708dd71bb64c4c6d6938f27d237926ebc2311ba6071c041808d077e35646de938f048606340c583ef07d60414083819f1bc6375c67b805d098204e2714c67d252138962e58a58800f1334271834b1a6d000e046806501961b2c3e587650dc2020c01c8007000600ec21081891c2e338421a819f04ae02f2711c2511b7d385e046806501064ec49114dad80ee19f42aa84eb09be4fb269ac0772625331e30493b1057531369638c4698930efc319863b0b5e19f46e98da31bd6379448dc68b0b2a312a121c08d00ca08c49e880cb0d9a1ef43ab86cb0f961b8411d808300ee19f49c7887b031a04140098109078e090c68e48d7811a019406586cd0f7a1c0436587cb0dc21b243e4871b0d62020c6d08dbf257a01ec2c58003000a17f40c682290c120ce415d48d38cfa314c62685ef18911a666e9887f1bd50a2e5d5828b2455092e07383568463020c03b867d055e08c4038938d0536092c22a8699242e218c48d8399020603a446b85f311a5246e9dc808300ee19f467d832f16ae21f46c8469988aa0a6c1df820b0d32487a125c231053601dc48d8231053601dc1ab824b04620a6c9c68071055e020c03b8e0f10c636b469a8cc71c2d36b61cc8103041636b40744cc78cfa331a70bc67d1b9e36fc345810311ae03a2707c46708d20d74391888510fe33ea442c4651bfd21fe33e832f0d162dc2391c46908ca38aa1aec4651b85092e118829b00ee0d5c118829b271a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc0ce810d16c60a9420b842e908b072c0e08d128d6b03cc07a8d60882f0dd422b8091267e19f404a8077033a0434912806501961b2c36687cb0f7a1a6c38084170d6a20ae68c815319e51ad633e809500ee06740868105244a01940f58017007a339418492268be311a410580031a86353414480910be20aa4303858b1aa64f8c32ec1c11a7517c610580031a8617c432e85571a9d197600181731a7517c60018d3f01220a240048d512786354a212d3d10be236f2105c00300ee19f41058d470cba025435a420ba41201dc105882b271a0a6c2128a929057082c00180770cfa20ac4228099238a10cc6a580330339211641592091756082c03b8845084a0a6443dc67d012a01dc0ce810d244a21ec217867d012a01dc0ce810d244a000c0cc85cb10e521ee33e809500ee0674086922511ad2116001819900ee01946a58d551a7e353439180730122116c04b938b0a7a0a647228d911a7a33040048d5103ce03b4345922d0bc629ea415d2091756082c001807700ca19f44158555099a21142098099086600d4019836f23ea355469f92d508be0f3c3ad878f0e0a4dbc001806525423502422c20b0cfa01dc4158555099a48245d5936d077e487c00180651aaa34fc6a687230b2a0dd49c583cf1a7a1d6c0f3878f0e0a08aa415c633241218ec1df85af1756082c001807700ca19f4004882b08260264219803306de0df48fa8d491aaa354496a83eb08be1a2c1e488e50eae1ef436680cb01da4874660482b8c66482431d83bf0b5e2eac1058003033201dc31e921f108a489421284f7053221ec047882b0b964b6c7188d2b0d162d5a415c67d012a01dc0ce8105244a000c0048d37105636ec184928101e635fa422c6330c760efc2d7800300ee355469f8d510e46040c3458595012e0a6447180e8884b19f4212472380064cda105c003033201dc0738845271a2dc4391835d0b96082c2328e1e96e3039c0709209271a2a4c33e80db00ee067401882330c7618cc1df85a496bf023c9404a938006066403b8d55041649b2422c00308ce039c06d920900ee19f44228b5f244a0674018810d04aa082c5494b5f88ca352a422c0e700ee082c4224b5789aa30d2422c003001248245d580e701b601dc33e8845244a0674018810d04aa2a4a43dc6330c760efc2d78dc9110221ea422c45501ce036c00181991aaa34fc6a6926d012214f412a8cc103ca03b4422448b891634a2549c003033221cc46b85cb085d25162e58d1a91af34dc466c1531a1910be2178d2a910b34c40a98d069103373c2ca8da090f7373c6d08d1b0d160c2459a48738472346a405c2931b411b862c98d528d8b19746a3867d012a01dc35ac19d021a054c67e4425812a49340ce8025021a1094074469d9a9648940ce8d29021a122e0a98cfe885f054c680442581f606e220bd2251a3619f404a8077033a043411cc15319e908c61e380c1a4a61ac2004c1cb039e34c49128d508007000c07980f51ac21d3c00180f30012359a041cda9073219f431d86330b5e37fc2ca8c46801319f40418009000603d40798d61000603b4079888080130cbc4fb4003810601dc118800308aa03240608239048a0024121845f1afa10949e7423990c603060018231010619f406082390486105c1978b6f16e217cc1b48d7f08470d6c5a44417800608e49dc867d266a0e6470291c508be2d5a11cc0c10006115403b823900e24ecc1549275082e37fc22b8e00882f1154301807724ea020c33e832f10162dbc43e841701d2122c5af42398006115403b80750cfa08e4211928f1c0a37fc2aa84eb25ad08e611c80c100061154041817b0cfa115c22e869d1c0a38046b38099243a46742178557090206d46698db30346258a34ec00308ba115c1188083065e1a744a28e2e8d3b08ec33e867f1c62487413e8cdb04b62a3211cc2310472374a34cd3b127a503060018231010619f406093b90486092c22f845b0bce2d5c1b493c5238a38042f6c35b27a5179e33e9276849719f41cc83691afe0d6c5044243a52637aa060c003046201dc0038dbf04864c3c209845901823722121c45d0d8a2a4c6e4400788aa4c4a001c2310106090c0018007048a0024145824b084b019403a867d0c7618cc4fb8a5f14b217bc12085cb0bca295c96291c50b5d092e1188003000e002414582450486020c046817b00ee019433e863b0c66092c6be8da114be29642f785e514ae16bc1df930f24be49c4065869d2441092e03b824b0005001e4318003848608c4041808d00ee019433e8dad00064e342f880cb0d961f2c37087090eca001c2f385ed0d320e646ff91c51c0223342e592f7084a004c00a8435031209240cf825704b6334c07e80ba8d33383c2f88dad011a19f41978b6f10fa06340c58011020e04240cf824704ae096c12c92e70d6a4f1c43f85cb19f64a5470f45ed8bce001c6d6808d00ca090c1188003271a17c406586cb0f961d9436487c90d7a020c33e85ed07322aa47008099243a118c7058cd28bdb179c0038dad011a0194121823100064e342f880cb0d9a1ef43ab86cb0f961d9438486e1010601dc33e832f16de2dc443e818d0316004c0088107033e091c12b825b04b21a6435a887f0bde17b41e784cd0aa91ad66868ce11b3e016c46b46998cfa020c197887d16e2023406a846708c617b497f868b016a) (ReplayFast.packedGroup 6 0x19f42178e011ace4f9c1cc85cb080a4ae410589830346334a217d295077e4cdc0379273085e2ed46d88d730bce01a49dc887f27de1014065820b01de3362217c32f252a0efc07f867d1afe499c20292b90416252420cc1a319c10d76319863b0b5e08c407f806f06ba38046d48dff07321f342ca85cb082f2ddc0c08989256e01f21aec6330c7616bc07f806f065e0d746d88e1f1c6e16545b2848d01090d7619786330c7616bc33e82390aaa13841ae85cb16ee4bb49dd435d8c6618ec2d7867d1b7638ac7208e4b07da164c5b68b7716b2106c2408b6084730cbc11c85cb16fe1a2c90d42398c6618ec2d78e2b1c8e149411c4347a412031c2338465068e38047188e37065e1a2c3534347868e3814723832f0b96486a1a3c6330c7616bc2928e0f0472020c2e58398847319f4197887f129a2db2118c0030cfa18ec3198c8d1936329c65b832f0b962dbc55692950b5e27ec651419d9b9e18ec3198dc30b5e22049d640c79b8a48246e7845b1b4201a40018c8f01fe3504037807724e63574063819d019603bc3fb8cca8417013407f806f010106766e7845b1b4201a433e86cd0f7a1d5c0ce92950aaa370c266837511020f3a0cec6cf0f5e1e346e7845b256a36fa063cdcf0c7618cc1ae846708ca22046e485af2759021e029808680ef01dc147828d1b5101de4058dbe800701dc063923f00ee19f4118809900060674019843308da0d1a001c0c7000601dc10584191a81082e10580030cfa08c48e28413018e066431d8633047209142d792d50d5626bc90e92588473218c0634231818e01dc33e8231012a06740189297046248940638417048a08e40018199262e172c9704417818e0cdc2f0883f068f489411c834702b207346bc43479a26070c6984231818e01dc20c80c700ee08c2125c47502fd08e603b824b018e0d1c91f8238868f031c03b87530d6908e620b824b041619f48e280c70006019431d86331a7e352c6a18287047209142d7845f0b2a4ea4414930c8497031c1258077247d092e063824b068e4e8c35a434781e6000c69d424b882e082c06383370006350c6a68d3f0496116422d883f1aa1092e0018d4d0122031c03b930d04634c6c391420b8e9e031e00180c70d8905f622a8457276637fa063c20b000601dc0be80c700e24e342128a8b0462070442292251a7508c633e91c50132000c03b8231068e352a118c67d013201dc1188347000601dc032867d1a86343c9398d5501ea117c06586cd0f7a1d5c23192bb06de0df46a483eb078e133426a85551aa108c6001807700ca48946a192731aaa03d422f80cb0d9a1ef43ab8463257600cc1b7837d1a920fac35f40c78cfa05f48e2800300ee019412580bf018e0024236855525762114266836f06fa48942708d491a9636cc020823100f5092e33e817d238a026400180770d3a082c0be867d013201dc1258347833a00cc985424ba67e08e4209800300ca35546a18d3f25aa117c07a846325760df46a483eb257a1aa4006822a847319f48e2800300ee01942378d6b257600cc1be91f51a92350c6a58d3f1a8201041f580f500f61ac43e486fd0dc24a820bec17d04964e34391867d012a01dc0ce810d244a10bc0be824b271a1c8c33e809500ee06740869225000606649c6823884970d1c0be820b175619749128845041605f41a38bab0cba19f404a8077033a0434912842f02fa2eac10583470cba000c0cc88730df2090c22d841d04951be6999867d012a01dc0ce810d0d6a489446b8a931056024403280cb0d9a1ef438086c90f921c6c35e82570006066415b92230bc64ec4916822d083600140f38309014a345c1358cbc8cbb000c03b8d550e46350c6a68d4b1a7e024422d865d0396002494a8d0e8cbb03d404b80030332019406586cd0d9e1ef43d787010f1a197468783090d4208a42f181e50df119760018077252a3544345865d02164d7c674465d800601dc94a8d5100e6052c2668542868f05f41a3938d0cb921ce0018199244a17c433e809500ee067408693288cbb21ec39142398be208e42e588cc8be3251469b448b9bbe36f42e58dea868f082c0be8bab068e105e03b936c868f0efc319863b0b5e487c0018d551a9a34fc32e85950122000c6a180f5068e35443458a7082fb000c03b867d08d2105c0be807105524ecc6a58095249a0674074810d11c505f620b8469041617c49128845041611a420b85f1012a489403b867d033a043441584690cfa01dc10584170be20254912819d004a0434019817d0bfa122c24683dc82fb11a433e8077110a1554266820b082e17c404a9225249a1ad40ce8025021a23941528105267e01942c588732542023c0f58705250e1e3c36d817d1a562d5e184814682fb082c0018199083a05f2549cd1d02a633da442c20b08d2105c2f88095244a01dc33e819d021a20ac1058469082e17c404a922500ee493435a867d033a009408688e5054a00cc99f887309162a4c442842e952718cc31e83dd07c6100c278488583d6023c94384591109239603b88e48be34cfc00180770cfa35346a58d3f0be2155427584df1a1e05846a745f1800601dc9898d4103d602446a180f500ca00246a8928d01964a1c9d3441788d201dc33e85f1012a49340ce8025021a105c15488e581d2238e07e81b8882f11a42f89225108a082c35a867d012a)) (q (ReplayFast.packedGroup 6 0x1b6624080808d8b155c001867d190e32ac972835b169e2d2420d841d16860d2c22684811902327c5a0929507ce328a35fc009267e0da432e86a78006067464946a580060674647465d80d2071c046867f04fa06d4351832f03d61a9c32e86bf1986096c0788a8f048e107435246bf8d560cbc32e867f06b6349c5a78d83083601445a186b5a33e114a355c003190e4a0c63c46a7865e01a404680030cfa324c6b08ccf00da040407781a31232252c4a4825d08361074961804319e11a8e0e3808d0cfa36f46658d5d034603c41ad869d83c6255c4aa86f5083a4dda211c6cf019510660048369068e067433f827d036a106419784230cba14946bc928319b5197633e8b49151a0d6c12d8cc2884719f46b08ccf1bca068c2928948883319f46de8ccb1aba37240d1835b0a4a25521a3c0030cfa323c6498c87155a0cbc21142318b5617f20cec04d00da490a041c51300fd002600480d701c606ec0418d471a9a34fc04880690526482499b8d55271614f4128825508b634f46608257003e01140ce807701de34ea0cec003190610dc8cf8d488107002407180d7000618ec3198083033a326c9048347046236fa1a3c19d24124cd41cc8bab001236a49a08e010006326c04181bb01a203742e5834703ba48e4202926500d2000c64d808d19a603bc06586cb0f961c24040824900a209746c5434781a2076404e424b80a24722118c255006a092a0cec19d0106000c9818ca6833b48245d580830012038c06b863b0c6608c40ce938b0a7a09540da803504960234001867d191a320465b8c87191631e4034830908b601140d180ef127a4b0c20d8938833b002411892090106034406e819d080a49940ce81b5068e0cbc20c85cb129610be9a3925a883336ec6bf8ce11a6e0c241aec1a312690d1e6e78da11996346c6ae830903461a1c4a0424b8b4e4682118d20901060efc00480d101c6035c0ec8183080a4ae4118801f009a0954105423181a20374040420b8cfa082c197823119f621fc4a484191afd08c629292671af2336c2e581a31295082e6e78ccb1aba4c1c6e44183800632dc5568caf190e21fc647853d036a05fe9838c78814f034406e80030fee323a041c08d001206ec07292a502fe487c5d581831c0236a41cc8dff26820dd42ca820b1a46042404185cb1b7e029c9c58d8b008a005c34d87cb0d961d54065929b01de3482041c6331b5203940bf83991bfe16540018c9b0c7616bc0418b77030226249a381b2841736a4072817f073237fc2ca86330c7616bc33e81431b32359c29280830b9636fc053853d034606d44c041838c660024072817f0c7616bc07180d7030636c471b92db068e03940bf8e3725b618cc31d85af0cfa0764718868b0d4e312c19781811b8a263429e81b483070024072817f175618cc31d85af243e4a9404681bb01c6035c0c1835d041608ec9c5853d04a209540da825703ca092c2178daf1a32356c4fc8d8106ea04240d1804501de005c11880a0885f0c246948d13197a1654077922c8497092c9dd92ed049719f457d8b25030224ea105c6330c7616bc105824b1b5e36846dc832f0b964aca1aec6330c7616bc33e8dbb1a6e38ac1848e4b0b262bec592939f030214f40da893a868f34ac1848afb165e2cd4197833b0bca371458688d51661092e184842f065e346a105c20b04730cbc676419d8006323c197834683070024072817f01c6035c0ec824b0472060c0ce8dc880130024001865d19350026004809705320954013869d06b9179e2f392dd0bde178c59e469d82061194074465d8012025c14c8183830609522f3c67d164a2cbc20d8b1686bb002404b829904aa009c1ae841f8206105e23380e886bb4824004809705320954125818381fe060a125c6330c7616bc001867d191a32dc6518aad123632ba118d3d50d81060e01380c7803e01f203bd2bf0149002631d863300ee002499b81c7038a233c7008da91b7e0e6469192950b9616bc6ff80830b2a060c5bb40098462351c0e58009018e343a118c1c7038a233c69180c7a52a092a03bd273000619fc0639209266e08c420b807300ee326c700839901fe172c2028081009e014402692b724b609fc6c58cd304ba248204ec00319360efc039867d27ce1014040804f009a4adc92d898280ef01dc33e832f013a36c46958e3700d207ac084830916022bf434585ef1c6208bc23885550e0a13343c786db028d027603b83bf065e0d1c07f809d06ba0c245da8d36813b0cbc33e885d10be2bdc57e841d0a4a17c42e5841f021236ec7238e3d03d61554266834b028e1b6436b87af0f7a1a8c38686e3002e091c0c38039013a095c0cf80b519c1105e1189209266e18cc001863b0b5e179c64d8e011b5237fc1cc806d01fe16542e584170105179e31992090c7616bc1189337018e0cbc2f38db11a5638dc96d830915f5179e1189209266e0cbc0638239068e119c07f806d0cfa18cc31e855509e6144c0424433926a0cf44a1442f861234a469b85f113f50d765da8dba868f000c6468c811b8e32da118d209266e031c03b80030cfa323c6df8dc51b42346c6e7806d01fe0c2422d820b077e08c42388555099a0d2c2028d5d01de499466542318cfa37249f2868b1651082e6e7863b0c66370c2d788810d0e2cd2063c0c724124cdc1a3835d252a0efc11880ff00ee) (q (ReplayFast.packedGroup 6 0x7840da820b077e1694063823283c303fc937400988e64eca003c0071a7e01a46a680910012351c99f8d4303320da469d81c106b603dc0f093371aaa025c22d80cb0d921f2438d9223276e095c2f1825303ca48b20f0cd471a7e06640f0841d0bd9078607b81c10122090c30481e0848703dc0e080690463032c36487c90e364eda0f0c06908d2180c2fe82a500ff162c9d44007800e002470083691ace01fc1cc8dd30c7618cc33f861b0b4e381c3068361175901fe6e98d6701ee36a414380690006326c03f8475020208c411c8d8b03ce078422b8dff055a182412180d701c6181c2c5822b0dfa1f2438d82b704ae096471141e18006326c08082391b16079c23a80f7037a0a1c034808d245a4dac0f0423980da08e2156c4750c06038c121d3af252a057469141e19b7e000c64d810101ee06f41438069011a032c0f08242846311d4118424381ee0a1c0348003193601b42f4823980a202020f0c6cd0f7a1c0423a81e080ff359c0de8003193601b40468e0508b2040411c8097054a356412a8405003e01fa11cc003193604042348dd301ee01a414380cb0d9a1ef4380806d1b7e078470392a10bd2164c02892cb1bfd078614380690c1217f42c592a082ff1ebc3c685408107178c6254007800e002499f81c7011a0da404180d701c605fc6d88ddf1c6e35cc034835b01ee0ab471881d91a564d141848aef16260cbc2f985e51b8a4ef493e417f8106038c06b800906d2001c0bf81d903c2094411c8d5b1afe344c18493db0d0d08e612b8699267e071c046823906b603dc9a2841d0696090c68c80670c1e49f21a5cdbb048701a491142399b4637ac9d2835f0d0d07861b4933f03c2090c6ad8d5d1afe344c184823884871a640e3808d06b603dc9a2841d0be2019c06586cf0f5e1d1c12185cb0d4e3682121c1c71b76373c18493cc83c3122c9c7925482ff00241b48007083205fc6d18d61048637ac6f2806903c1029e2e58e46810700241b48007267e071c0468003014e329c6d88ddf1c6e35cc034835b01ee020c04b834b01361a7437a87af0d9e47e4065434b9bbe35cc07b808d19b206d40d1895b12ae17cc97e42ad9ae638dc0e3808d0cfa4ee434580cb174a2d54364818125e9020e6ef8d7306b6000c653806d06d20ab46e286bf065e024c02680f9082e020a053c00906d2001c053835d02fe19741a58003033a321a353c3090d0f1a1c589434b812e4cfc0e3808d00060d6c07b834b1b76323497c869d0dea1ebc36780cb00ce4a9494a8d18869703dc1ad8097038e023403486a708b6032c36487c90dde1a740e3808d01ee01a422d80cb0d9a1ef43ab80030cfa119c2aa84cd0696320494a929d19451a9e03480f706b6025c0e3808d000619f465b84670aaa133434e86f30dea1ef43d786d70d9e032c22b91f102122d5a34ec0f9009a01b40f1819f0db202da32ec537267e071c046867d036a0b9c0738555099a19746ad8d7f278a330c03480f101960d2c3668d130f7a4a543ab929d1add19760e3808d06b603dc34e8cc903461f8c32e469d838e0234034865d0346338422d834b019632f436692330f7a0dd42ca8757079d197633e869c82ff00241b4800702fe0674001867d196e321c5568caf06b61a2c5d2417f86d206d417380df01a605fc1ad86a70cba01a444c868b1b6905fe0da817f1afe35e49578aab24b51a9e1ad865d08b6078466d86a583461a1c4ad465d8cfa391c6708525034625520bfc003196e321c0bf8cae86bb0da499f8da31ac2090c6f5806903c237943538069038e023433e8ccf01de032c36687bd0eae0b9c0738555099a0d2c68e9295253d0b9e04b867f24ae09420f0d33f038e023433e85250d162e940f0854101964d4c3c640a780120da400382ad014e1064123806d05ce024c07c841685cf00240038369014e19fc13e81b506ba0b9c0048369267e19721aed33f1b4201a43514247800632dc6478c870b960cbc9b040a79b7a2ed46f540078012029c04b82a504aa0794013801f0c7618cc00380d101ca181c12386c50006323464392e500d20d6c8df4247804e007c001863b0c661b1464940078cfe025c152825104aa07cc1408027003e095c003933f038e023412392430006323464392e500d20d6c91142478006324c07c9324814f002435280a71b6237140f580691bbe35cc1ad80f7237d029e35280e501c6181c06880dd001218ec31983690832076412380a7065e0d7402686c5a59616aa1aec003191a324c6438c8106b60c24577424780120da435280e501c6181c20c81d90d32162c99f81c7011a19fc13e81b50d8a0cbc1ae824705cf356c9418cc8848f01a495081eb00d21c14380878f0f7a1b44385824d048e107412d82e701950d766d18d61274a0d7466746c5a67e36f46d08d5d1a3601a41ad80f706121b9a355c67f04fa000c64786ab19251a9600486a51b8a0cbc0018ca700da377c1b48d7306b61afc07c804d010611d404082318c7618cc202848d0461020e33e8b4916aa000c653806d1c6214e45a380830ab11afe6e28ddf0cfe4d6a352c009267e071c04680030cfa0da43528c8d1b42368c6ad806d02020cbc1ad80f710e22d3c5a4841b083a2d0c06586c90f92120437781e30342068c6798cc900aa01fa352c00906d211a499f867d08321554266865d0d4a0cbc35f819d0d89) (ReplayFast.packedGroup 6 0x10c604c8430846b01c411a423380e208ca12ac09704a9093e04b824e84a3025c1284253812e094a262c64d098914c633e85308a6719f429945358cfa14d2297c67d0a5d0f7603983dc829301bc0a4414f80de053a042c06d010902de04980b6816b024c05a40bb812602ea0a6c06f0299052e037814a8b03192c2c045898c9616222c2c64b0b09161e32585868997193426544c78c9a131a261c64d0985132632684c8810301b404042fb8c9e0bea17fc64f05fd0be632782f88cf3192433c4689812a46420cbc095032d065604a8194833702540cd43df80e60f7a1f0c07307c10f6e03983da80fb104c03e4687812e4dba044c00301111976332877e8c1f0e0c8db45f380e2462a2f8c003196d17b60018cae8bd3000c65545e78006329a29ec003194514ee0018c9e8917000c64b44838006324a217c003191d10660018c8c87c7000c64543998006321a1b0c00319010d7e0018c7c86bb000c63c43518006320a1a5c00319350d1e0018cb2861b01bc9184187811a041c0d08186855b1cac105c7b50e29060e2ec868282fb0a2407b835b0569029e1868708813b01cc1f140838f1e1d2203fd3930e0901f600393a3000e0a741ab834f01ca01fc29e8225036a0b14301824506a201f4123819880fb001c14e835701ca0d3c03f8225058a180c1a882450cfa020c003829d06ae03941a7807f044a0b14301824501ae4dbc00f853d036a076c0eb926300062ab420d807d06a22d6c2f3809d1a7e343c1828d44813b0604156407f80fe0274053800724c60a741ab81d70cfa2c9c0be804d03b6484c9078081081e15620bec0031902325c1828c8c814f01fc0cc8007053a0d5c0eb81db24c64c542928d7902b637da04ec07f0332001c14e835703b6498c33e81b5013a029c2178982814f001c1ab81db03ae4c542928db51bee0d1c182893c813b000c556818280ff001c0be807f009a484c921407f800e0a741ab81d7013a076c0dd80e5014e34fc69d8d511a824cdc660828d251a181c077807e814f001c0da80a7053a0d5c0be80e5069e19f410585cb2456180c162842f1292090448f420b841635721a3cd790346336a053c007053a0d5c0ed85252412029a156c41b1205091e33e824716f206044c9853b131d091e62788d30bd6311a041c8d30bca020a105c67d1996068c48441838006321c0cc867d036a31e40d1898282fb000c105407d8cfe1ad2004c08b01e2097c02280a0800f001c0018183001205f49c68369000e01f4912800319263204643835b263a000c6478c930cfe4cb40868c7904fa47d412d81d5152e1a24657417d800e000c0be818380fa326a0bec00700120da4123807d855a060c036807d248603440be42ad821a4d1c8fa4247a44a000c6468c931902321c184835b13ad08c617b832480130024038800702f606649ac801f006247d4068807d00124e340018ca70417323c90485cb196d029e0538dc883c300cc1dd40cb812a075420f4009800e002400180cb1935060e02780950cfa4d5a0bec1b9249900260038009019703fc03680950cfa01f43fb801d009e4d5204ec06700d23462004c17b0332489404a80030cfa32346538c87190201a4149809103820c249048cb708b6172c6479333271614f414c825504ae322c63c803101de011403b91f508360754594868b195d001e0038009013a351c69d8d4306b60da40018c83234a350c9c68d410cfe34f413d8259134102760048007271a482499b4009800e4e349398071000619fc04e8183193638046e98dbf00120e642e58101019602040278051009a4adc13d8d8324b62482065c3991ba6000c64d863b0c6619fc202861b1c0e16946ff860d18c900266e98d6701ee06f40018c9b271a1094154800902fa37fc035837501961b343de875708d2181c2c58e0707920fa48fd8dfc830702741b48007271a000c0c18ca71ae61afc02682468307001c04e836903060784118832f0416091e0389300848707c410f423182020da49c6842500e236f46e78d5d06b608c420292651aba06d43528cca84634e346de8d5d06b603dc22d81c724e6370c03580cb0d921f24377823101261a72118c06b036a1a8a0f0c007013a0da40c181c7271a109493980710552002423486030c1207841979301041719f433f804f009a4adc029925b08a625244a5841b128d07866de8d5d26e6370c07b806b0461060e9c680030cfa323c6498c87068e1aac197824706b60aa423a8009169e2d243018ca308362d0c6598483089a2d041f48c9e813b001c9c68071000618ac31d86330cfe0a6c04e92090306326c7008dbf0732172c0f08dff0b4a381c119858f003e07c48cf8d8b0b0637f42b88c568307482404e800705364e3403880030c5618ec319867f0306329c6e28e37065e078470f85a51c6a08cc2c7801f03e2467c6ca85831c2215c45b94183800e02749048183053601c431d8633277e078607f84050102006c0108d910a9e466a0c1d38d000632dc5da8c8e818f03fc03880c726b10276003938d24e601c4001867d119e060c64d8e011b7e359c70280ff08b214949048399250a172c468809d1bfe2aa43b287cb0d96032c07787f719a5060e0c18e31241238dc3458007271a37146b98003194e19fc0f0824b19b206d413f8d95034609744934183800e48240c180ff05364e34038863b0c66)))) (q (q (ReplayFast.packedGroup 6 0x90419a85cf0dea1cfa475c093012e02547a89083034e3eda437c86f068223aa3acc4570eb1333e04980951997332c6674ce19ff606947c94ccb99963f3c0d28f668feb1a343fa4ccf999e421a357c6af0f8d337e327868299b700ac00d864f0c9a04fa66cd0952176068c7c94cd58132025425385348f1f1e3c1874cd38cce19e2667cfbb034e3d52665c1a103463cd2664c1a51edd331e1fb8571143d330e51e8a2b07222862660c1ff0402191a65ec08f050a1ce2213c45706ea0f3c9ef8426996f116c1ba8595079d0f362ca83cc99672de49544caf812211643854cab8526073c9584ca780aa03ec13380b8994714c48ce4c9f88e60f82635c68d18d5326e2e085bd17c531ae3498c6a97b716dc2dd85b317b5325e349868d17e12ede64b8c9b0d1e1a445db4c9b98ea1a5c5dd4c978d262ee634686951771322e0378c8a9327143424f8992915f157c2bb48a780be202a44fc8a7113e0e4c45748a7872a0e3c4534c93991a0caa595c55d0ac22caa647cf3d02c23c92646c6670a2a1dfa645c07309dd10862928420990f016c09e4c83812e0a8c0744c81823247ca63ec37b00b2114405c85db077531e634d86b298cb017c01b40a7850a0ad40539378989f117c2c783c8989b0744089814a96db11c41f04aef88d62db2375c1d315dd10fe04f843f0dd606aa625c50d0a260ed2623c27505ab03ec05c42cd85aa034c1664bb5816606e25d6c9cf13a216f44e44bab90f60db25bfc55d0ae92de62538530828304340ca413b8282007409d4b7789421cda5b9c54908592dc625084c296df146c5a14b6d87060f725b2c6330efd2d8e33e8682877b159c107858287670ecc01083bc96c303f405c4b5b80b2111c1be83b496b31dfc31a858296af1c141744b558c86161a5a7c5470ab12d2631a877e9687128426246218ee21e5c2b9862109652cc610a82fc9653127c2634b27893e1312592c6d70e212c5e1d58586960347949a64afd8ee61cf257bc567006d1e160468091131e126c3c2877309692bbe1518352955b159c2b28036955712842974aa9857e3702549c13305f92a3e09381aa8e031c041314a8d858a0da2545c6e70f0d27ee16c833493f30244047855f0ba1264e09984c4931f126c294498d85464c8a375c6e70dd52626034875b25561fe4958800d0455260e00e821a87ff0dec1ff83da9303016405b495785ee016c110475986ea0fc4060c3c9018201ea3a6c06709aa1d343ac814692ab193c3258220868b010407a83f700f5020e144835b0e72020c1a2494d929a3acc0768f6c929b03cc0778e5a8aa31544253852e8a5714ac344494b80be087c10e803502660eea4a4c1190329251e0e88148928b129c2a3852e8f9f0dec27587ce92870654925811b0a5d24f616780e7092924e62078084926b138c0a6459d807e01ea2cbc5970b3a191a313c62709b50e1e1c383850c8d249e047828f249d248691b822a923f0dfc1da491b88ca0f723d2c2750f491c6e38d87850a4d239614e82ca91af11c404e48d580560522469c37b09c61f0a468c06f03ae03a2467c031026d23360ec814885a30a7c1684899a40e221600e91ac91031864341487f8aba15da168c84505a121ee14e81db083d1f8e0ed87e290e704e40a0810f05f121c6287849f0e6d218e1b883c690bb13340a548458baa1a0a41fc10b029520ae02f83b490170dfc1dc47f78dce10e23f1c2ab23611f3e23883da8f9b076c2aa47cb85b20cc23e4c3b7006a08823e1c46507b51ef606980d106a51eee01a83b68f73192434147b7850e164430691c104551ed626a81468f6700c411147b181a20d5a3d7c59306e20f223d3c46501391e9622780b88f470e942ec86fda3a61602313c6fd0c4d1e8607e844d01711e6e1bd83b88f330d6419243818d2e0ad21bfc38106fe191a3c9c05704ee114405c479184ee1a0a3c7c7310e491e3602791ac8f031ad40f14777850e1db6078804504be1d8a3b5c05123590d2634783488ecb4a9c1e4476381164a2203bc08b00ed1d86034922c8d4301a43504757850e4f0a354c06b0d511d4e047937c8ea30a249db474f81222aa22a2c4610a891d3622c929a8e9719248d9474980b6470a3a3c28d25a11cd60018aac8e5f016c990467b8c9219ea03dc06500f508a60348228814b022c0524249811e09220c4c08d03110636046818c879701ac1e543c980d60f22050c08b01410f1e03583c6879f01ac1e743cd80d60f320c5c08d031508be034822e845701a4115422d80d208b20a3c067028d108604884208147022c051424d811e0932213c091084d1c8e0378aaa8e371f0c3dc47198f861cd238ac7c30f31005e3de80168e171f2492e47098f921d8a382c74d0e5d1c063a687188ddb1d3437646dd8e9a1b7237ec7930f011bee3c987768df31e4c3b646f58f6a1e9a373c7b50ed51b863da87608db31ed43cd469f8f9e1a7a36bc7cf0f491b463a587b28d9f1d2c3d146cd8e961e42365c74b0ea11b263c787b08d8b1e3c3d046bf8f5e1e3235ac7af0de91a6e3e5869a8d571f2c37d46278f76189a34fc7b70c4d005e34f80168d371a6c00b468580d21a120c3c1bd030d1a9e03893588ceb199433a46a58cce47aa351c09723a11a7602d91c68d3301cc8cd442b813210aa05ec093017902e604980b88b07192c2c142fd8c9e0bf2216c0990859) (q (ReplayFast.packedGroup 6 0x8aa6e6c07300da3734470c8e11e1d3736039806d1b9a3c0c1f98f129b9b01b41f383ed1e1137260f783791b8a0f942258dc79b761a0a6e2c0e101ba01cc037863d0c6619f427985549b7700a400c864d0c960ee21bcc06d00e63c4478d83ed1e4107be0f783e500e601b401480191b76155c2f68f111e420fa41bc4dc3808e096c03b45ad898216b21bcc3791e0d16b66e085ac9acb35942174dc1898236fa45cc0250032193c326813c915301f42f3489f913e22a41c888b89b7736ec1f583f700e6155c8c04dbb9b7607ba6dfc02900320ee42ec83b486f313041bc4dbb80060f9401480191b7613041dc83b51b7b192c0c14dbb80de36ea6d4cda920cd36ee2ab906b02b2430a6dccef307d23baa470cf0507d23c721bcc3b9076a17642d6437787ee45fa0f7c1ef00da01cc738900b201a0fe42ab900883df07bc1f883ef2026155c80a41ef80da39dc03681ef06170fb473c41ef80da155c73a41ed83de07b434f43078b2a0a5495892ab079e004c1bc837725020c2c18386710d3e1efa46cc8d911c136d62b1858291b316ec2e088d89b67190431a84f28b5b009400c8cdf027916a62d686350b5136c68288159215d36be29781969b5b36b484581a51ed536b60d381a11eb136a60ac90be9b4701cc037902902a63f4a6d0c029003217542e983b69b3f03840148d949b3336647318e4d034639826cccd991ca2069474c4d99834e06847274d958baa10b2060c015000a03026c8c5d30b01362e2ae85729b0f12648f44d83858a0db26adc06f00da356a6c0c5db0d0535fe09284b89ae7199c6b94d7da76a0ada6bcd0371d86056484f4d7380e601bc24f84f29adf20e4347882e9ac339f40b18eaa9ab7354c6ad8d611acf39ac0ad8e5e9ac301bc03681671abb05447434d5b80de354c0368e7d1cc605547554d539aa605c40ac81651f45354e6a98fcd02be3e6a6a9c15302d6408a6a8c22f2476051a6a7c15921653526092934d0e5a1bec6804d4799ea4d325aac5db042a2d5417c4d458bb616226a1c5630b5534f68d6801f24511aa6354822a9a77079c69cc295045517d602685f49a6f0084014802f006a46342634d3588e60f72698c37d085507ee0fd92289a5714940c64d29838a04240a34d27821e007c16f81368e8f0a3411746d1835e05022fac0f901010ace04885cb03d61d8411587470e0e0acc36885f49a470c6c4e84c8b8a26322c8c94acf836a06e408691f28f0f1bd43c349738dae1c92495c92b024204944b9492b9256048c56747a78f4e1042690c04f24091cde28e87369a3b0e4c68dc55f0ae534661c885c10ae5345e12282ab0bfd344e0da81b300aa02e2687c5630b013436170812d05f9341e2ee80b304f9078600e81e099fb016405e4cf3a2963bd41f5914e99d33b2488183eb2209339e2af857516af2d5c3cf4ce58126025c2ed821504fd2486490807a99b7048c6804cbf8a2e334a479c6650ced23ae8a29063060a4442465c02d245122fe28a8cd2916f0c3c06c80d706ae0d9a443c6fb0965212e2e986828fdb3f347dc81a31e650c3e18788370fda21f4346884a90fb1a4c437868d11e521e628c84c290ef1b64395486f8126025c1628ce490db0b5c8ee486b85ae0baa3f6c30f106e1fb4346888690d31434593485f9f8e068c795485b8a1219c2426c25d04b23e1a416cf7504b6439a3fac55f0ae91fb6187883719da205c41687ed0fea20cc120884c909f0d5c1b4484d81b2035c1ab886f199d20ce04b88eb1066068c0d28fc8906723ac04980971e5e06847b1482d81320254341862f19b614d43e98821012602540c08cbf19ce069c69c481781b2035c04c880386ae001a3f6ccfd10aa1fb404c8097012a1f4c4108817105a060467447ed8baa1f863498832861f33b418747db8836149a187c30f0fa60c8c3ed47df8a2221623edc12110050c3e426802b00360c8c09b831111aa025c04a884f0fbe1f843ed82db05d61c94398851b061e1fb442cc6670efd0c3e16d830e90ab026404a8cf2909f2024426802b00360c8c09b88d501260254427851b164e21e40a288be909f2024426802b00360c8c09b8b6f10b12136015801b064604dc06691ad0622235404980950fd6213c42f87df109a21a416c82eb0e5a1bec45f8d071a0221ac04c849b128a21b23f5c7eb0246048442a47eb8fb604943f5484f909e00ac00d8323026e0c4446a8099012e025443b87eb10aa0b6c17587250e6221644a288b7061f198c0a2885b061d213e3e9802b00360c8c09b80cd235a0c4446a88cb109e0b5c175872d0df602640498095117e051443c894510fa126c683c4b502ba058473148cb8056006c19181371196216245fcf991e4a068c7cd485991aa0c4419180d9005a48a464682db012e025442c82eb0e4a341c42d8145061222fc0c08fb490b73e7c1978f9890b3025442d8859030205147cc4d0785b61cc49778333030222fc66ac66323c1232e015801b064604dc06c80cd235a0c4446a80d70132025466a85330a6a14dc24b835705b633fc42c88cb05d60d043968fa51cda1bec0b084b49a03126427f84b499ff198c0a284ff024613648ef84b499fb00ac00d813899f7090420d9125208a0c2487e4cf785d633d6382877899e7128429a4cf185ee0ca2676c093012a06d2674c2410836424a46ac0d711a933962eb827c8e7f) (ReplayFast.packedGroup 6 0x10ec2168769070616a436b88290ac21742060c59501811be64008715108e03f438986f910621c042e984350172015402b804d0ff602447608fe102ca427237cc7010d0219fc048808b011e176c2eb879104de237486f89f90f521be421e85712261211e400871501fa1c0421a871101722096010880788c610b2388c7130e02024404585db0bae237438889f88e271c04048808b011e239c40385d311b6081438982628ff7209410287fa908316542d78828902b11c426f83fe900f239c2eb88468f570814131471783e248a238ac68f10751c4638887a88e271c5c388c6f908751c0638085d910291c06412808b011e1c4438987150baa239c42489f9040a1c043d547158e26022c0478841040a22c41318b2513f11c4e2eb85dd11651c4638887fb0bba2052388c08b011e081413187130e221ca436b89f90e2a188c2ae82e910521a4c18888f311d11c56047808b040a098c38886d713f21c4c38a87290aea16c42de882911d2199433b831105d20b5c4034e0b824a3402703c50f098537f62618df78c6e1dfa6f1c29b046d373e018801d0441371e0f882349b8b0dc41e54dc181fa02ea670c25902f91aa6152860081830304354474783d61d1a664cce1212922ae4558cc92119195e32f86570cb631b20b7c16f1cbd36a62df8da898b716fc2dc85c318b52f9e5f08be70bc62fb25f0c5eb0bca2f826ddca270b6e28826dcca1f1b53170c5334be5872a0e4c50b4bdb8b6216fc2de8be497af2f745ed8bd69b4712842984d9f83aa05022b5c56b006d34e61bd87c28d4707e435148d98226481a464c8f71216081447c48c78596175c16945ff8b4a19a40a545fd8bfa039c2ff48c59cea057c7d648c1810a48142d6c0d500420f6a03bc5951a71009e01385ad07ca01dc1f583f1118201bc03683610d06371483648c180de36ec692407780de01b401383610b5a31fc03b8682916b1494747407787ca37146fb4027804e054c45a80270b5a01b40a880769177126c25948b5916a0f946e283e51b8e01b41cc48b582a2009a0cbc52d032d22ae0d381a11eb9227e1fb8e0c8b5b009c44f811f1b4616b244fc02702ca16b234dc08f03d61a6a183c3071d1916b6036807300de3a34013830782a23ac2159c77f03df18dc26240cf8c821322013cda90b5a01cc03680271d6201b403bceaf00da0fa475c40279b5216b4039806d004e36e477640279b8236a42d681ef00e601b445a83071e063c4c039806d0a7a0f940138e5911561a0a013c06d00e614f40e183e501de011c34180df00e601b401380770c32175c3098d9f1dc6093c78a8f0d050e3b642308591056501de07080df019e01cc0368063004e125421a85dd0886093c7868ed908b20a3403b825b059e3b8a183cde30b5a36a40f78dc100e601c4460889f0a3614341838df70b26135446288c90b52170c30988c6860f0f946d488b503de22ec46088ab038601bc0368e951cba03bc18348ab81c2033c2278dcf0929227e2d68da900da227c73783e91cf1227e6e08da90b5a378c0f7853707ca01bc0368025003204f417b889f0b260fa474584d5115614846fe858511b201cc03886690b5522ae28a881c913f36a40f7806f00da227c26a8e94913f16b46d4806d1e120f946f185ad1b5222ac2908025003204e446080dd113e38162278443036a25148f94e03850e380a44fc3e501c2033c24a85d3113d23060f788bb1b5222d4341489f87ca227a45dc53701c20374039806f00da00a4012863d0c6619f41b092bb23ea13dc26a8735117522d603680250032193c326813d18f50c1e0458de30b5a36a40f784d5115611746e084f900da018c6588e79068e1a0c45a850d11920c1c79186130d26231a45ac06d1e12011c29b83e5004a0064290813d027237f417b819f0b0a227c06f80cf00da018c21a84870bba110c05182cf1e321af47738287195d22ae03686490a2a146c7848347116a0e4c1c788c1030622aa701c28d1da937de037806d1d160fa474a4dc19b5216b4039807100da3b3476583e91da136a66d483f71b8201cc037907502b24332052c25f014936a603985ad1b8201bc6d44d0f8ba6343a6e0c3f107d616b46e083eb0b5a0fc40ac90c49b9305648364dc180de41b22d6cdf71bc60f940148025003237242608dc1077204f417b85830c7616b26e4c3e51b7601b41af8dc89c03397c6ffc3f11f61231e28688c69bfb01cc03786410c6a13da6fbc3e51b7601b42458dc89bd70d1c3414de987da0fcc781430b861639d26f2c3f107de404a6f1cdd303dd0dde1bb916f07f245c21bbc3f506ed377e1f583f107de45d26e9c5370ab10de60f5876083df07bc1bc8dd307ca0fac1f78ddf1b76384a6efc3ef07e20fac00183e50d0637148ba4dd383de0de400183e500e6374c710917f07ee37248b74ddb851a4b226e9c37907f20fd400183e500e645c47138dc98d06371607080cf0896368424a471d88961a0a1bcc1ef06f20f9407080cf00e601b46e484951ba61c741f683f31e0636846e2806d00e63284341471d9ba6377c6ed46ab8d561c726efcdc507ca36ec06780e1092a36843414ddb80e601b46ebcf1307ce3c226e9c0cf07ca038424a8dc500da32a40398f0f07ca1a0c78e8da107d23c126e7c01916c237362eb86829b9307bc6e48dcc87870a1c0f3825f00ee02941e186c1260a))) (q (ReplayFast.packedGroup 6 0x304e3468b828f4b1e94608c31f21052e5e5cb850718212e5e609850117952e265cb850717112e5e5cb8501170d2e2627f8b88982313fc5e84bcd85320b3a5e3cbcd178d2f3e608850709fe2f3a54cc5090a162a62607c6690b4d2f3628384ff17992f1e6078501178d30466088501179148ce18c8abaa4630c4c4f546ad8cc6127420d85390d5a4752916c4f3119a13b268cc55f1a3148ae32986591679489e0ac905496e72dcc29a521f86f60f7a90dc5b518d148662e085bd1449485e20d8bf8a3ab14e48ea52158f8219c2909c14520a9480e14e8354a3ab12748ea51c1872a47028ffc44f0d0547e622781b8a3e30c9433b51eb8c721dfa8f2c88106d147863478ad697e7177c3414a9597e61a3c5f748bb952a1a44559477d8efa22ea8eec88106d9476e3488a08a3a70c4417c51d186460d9a8e3c6651cb1221e1c985bf110d470e06a8554974b2e94348869718a52e965d28ba18d1e2e828e0c393178146fe0138888a32b122423c80e88f0f1e1c8ca4a8b95160ba25d8c205176222ba708d0c31c2146de1eb85a496af2d5c2ba51b38cd2191c2b5c5690ad53e7e1c68f9e95cb0e742644ac380be0edc01a821e8f4b2b943d28ac299eb143c59347098e121af225bccf5096d46c610289b69a830b5c1898e5a951721dc457477d9a8222ba21cca8b08711366175877d09b114fe21186bf0a7d469605781b8a33f0b5c189812505d5466e0bd81b28f67016c3d95045863641128c8c5d50f71098e1028263055a0bba8c5c20519cd460e0a2904ca2ff16fc4d1448588ee12128b8c7870b9945be25b8d411a352dfe2da8b7ea2970c9465f5131872a221a892c1b3036a444602a813ca1fb0aa40fd50e7824a33da86fc1170299430e23693c0a17704bc10c82fc9cb7049472d50b383e216aa857c46d08594236334908ca13b158c2c250958ba636d2849c5d30b1142361ea85aaa117007c01a83b4a1070c644dc5079a38a13b2428c02710a141ae1ed85a895cb0c7c18d8a1295932b9c564841b15c9419e07d82cea0c7051483c41b7812a024c0db50458626275a807c0e701aa0b3a708d1c52782384427b4e179c2e114a7f0c64b10953f361d58fbb86fa10b27dbc51d1bf93ed62e987b89f3f125c2614f87893e14442614f778b56169c7bac47307b51df6393877c9ee70df42184d4b893e352a5abc61f16ad34ae2318d2b08592e6e5cd8bb29a9714446a54f6f8536186a7b5c033004204da7b3c2a3049d3d8e16b81210626476c0d54f5d8942130c5a1837d1eb301741db4f558cd2191a78dc4a100be016c2644887910e346a783c3931a3a221e443879c9e0708144d04783872a1e0a776c6390ced2ef61ca83931779392e72589329dc7118c7714621872a1882771c48727813b66314862d0b493b2e0a484f699ef33dc25c4e319c621e72760c2d70cc21a7a57bc5890b060ebc57b48a1804e228274cc2d705d139be43b82ee9cb733dc70546dd824612e20bcc7790dba05e272cc51f0efd393e02b80bc9c971a344984e4782f614c2722c057016d2ec643b82ec92b3256434a8bb09c8338f453e8691142538f634a868d142938de02b8e3581fa02da718c6fb097125664cc869112b138be5c98691181138ae0bd8b789c5319a42d24e25870611ac2164e238402095270fc5bb14c1387618a89e89c2f118c9544c55821a04da1e1c0f107851d063a086910d1a2e8a3a0cba50d2a315219ac7410669385670a868f0d1a307a70acc210d26308a458ce150d2222c270acb9d0d2a308a708c0e50291383e9718691265d377e018803304aa039c9544d2381c603946914d738066008409e4d5580420882242c48501d135361968d889a97199c2764d418df61e7269fc46f054a348a695c38906fa1602100c20103e6160a691c255006a4aa267fc625096932ae2b18c1a983314e460c4be997d2307264dc10305a5306e33285a498330f148c14be98bd630625f1c5e50bde2f8a5f0c5e50bde306a4c7c4ab0c8d1e0e24d898f0f0612ca5d8c68d12b523ae29c88ea97370c7453a4b998c521a0a592c9fb23ca4ce24fcc9f9173a1a3c5cc49f98d221a5c6104927924e1a449a1494797c22fa2493d365176123d61e2900e91df0f1480448ed875e23a610b858691cf239c347868d18dd239e99d8c7291bb2374347869311e92376477868d11d9236e346869315d522ce423868f0d262bb2458c68d173521363468ba89093100c2d4484795d61a345744841854a180a418c6530cb22aea416c0290d0520a60e389268ec703c43b1480388de32ca3fdc84d10591ea60348caa8e9b07343a640a5808a029234dc0690d350dde6ef83768393072469547a58642348a1e6c45f07991da62d98c9a8ea7126467f4751851e1d4a3a7c0f70ea1151622b874e839f073c2a2419783aa065a38ac5b116fd1c4e08989468e2303f43d24701811a19f40488d4d238a352c0478d41271a34fc6b58d550c7618cc42040e18cfa066c019924b01ca4aa40e980068053037c06e80290cfa038495488028df314446b9452b83aa14aa21dc71510621be421d808b0122175c2e988010e0208747bb47018ba6175c3fd443b8e2a10ec41846d788c64f02351d3c1085a12841be84c8887710ec37c808b011e200438a87110ba608743fd8f728877200438a87110e261c0421a80910116023c351861308c6) (q (ReplayFast.packedGroup 6 0x1b2e0a8815b1e650c0e181910506124502181c3050606443a363c6cb0d8d24e60808938a62b042c9a38148a6271c5c02880d323594c46027813ca61f053c0a680d1003a0202235c46b0706027269dc5911a761c1c36785c4a61b26241e4800f801e00543b0530b871214d42988585260f0df485753018bae09ea97fc10b02994bf61548236a5f7075c0a745498a92118c2974b57824e21aa30ec61d16ad35f607a8d7d00f5088e02f82229ddb3bb417c52f98ad20f5c2d543898c8214c429a8389215d4bde322863909e14bd62d08410a36b19f466f5079a36a41e28a6c05f1f0535ae2ca8591229934fe2ea85dd059918566b58d3f0c2a18bc29846158c2a1a0a976c097012609e43fe47cf87fa1f3a083c107037a06220cbc113032d1ed60e687b49f4305940ac8fa08ebf1dc43af52e782b240da82bc0f500f53bc607687589a9f415c6a78ef0a5c7126426b52e1824a3eb296ec15302a23ae263ccc7900f54b6e2eb82c50c354b5e3268647097a0bf296ac1db06ad23b62ee88ec962f176458b40a581e202921dec5db07790f0e03583c28107070404147658b2a1d9403b52d3890e10b2968c2c3057a03a2965c05d239604e2964c04f01014b1e28c8558a58b056483952c380ba0ed27f9c8c51fe63bbc0a99054a57f038c072860288a7024c04c845291c30ddc47052b98552186a95bc6370c72047207cc0f901714a3e2b283a10b012d4e94785888f7b05940a88e8486a7167c323428b83b60d4a100c28b0f7a2d4c10a8200a4bf0ec492f52b5894212948f9529f8862001a5a9d29f0f4a4a7c19687bd0516174c3258201042e48145a952b3837206d40868c86a55f164c5104bbb80ba04f25b9cb7317754a9e31d8580a4cb4f0400342018ba609fc1009264a10712a41c546578cae420a932c27f05020afc12a523f843248fa919c31913ad3e260dc81b502523e22755c9c708362702130c24104c12de62a38b788f7b174c3de8d0f0c960a2c88f4d5d9aa63aac6ae8e6aa23f4a6c34147bd890e1ef24b9c9730b9d1ef63de85d30c962d8a113c483044e0d723dec5d3253e1b5c3258683000e1ef493250e5865a439288ec9c3137e0e3c4e050e98742128c26447f788361fda4c7c669131d3e2604a80369eff1fec88e8f7f04be43727c1c09924653de67bc911f1f1209748744f799ef2096412f8f829ef33de412d90e095070cf419d8a82a54b120c0038d6507c548d62dd8a708327064c91a52a385320942835cc0f20d5491634193750369014e029920491cb038c92247bd8f7a2392950c5d30b054a7e14585d30c961a0c0da81b9253e4c7c5464227844a089c12d842ea53f192c341863b2536161c0da81b925164c7c3978366918b23140b581551d21485e0e991f29873090459249838062260a615cc2b242e30e294ec05f0b014a6e01481b503720254945810d263e0174003923386fa00da18fc31f24654a36218856506fa161a8e9d2971faa39d40ac8fac863b0b14140428b863a4a348e9828b00ae085494451d38ba6192c09986830c7a18fc26490bb05fa0eac10a8b608517174c3258683051618fc8e95297a52a3a440b2902aa52b05440a98eb4a527186c23f9284a51b174c9469254a52318ec2c1528d80ae4a34188831d1b064a22947c3b50aca160a5adc2c504f60da415cc2a304a90a2e2e98db506b217d40498609033e192c341863b0052122c1f1858716b6001c1b1848307324b9494781b306a24e140de83610212078c37886f70dbe49ec0c487351aca095c054827b05721f8c2f9828a9acb08946b2528f96b6001c920928b239602cc1298d64a51b17d42e9864b0d060ca424542498b960922945c035006219f48f9924101ca499e95d8006863b174c325831d24ce1a0c31f90bb2511470e06891c2a4cf499c2e9864b2516494c2c3528b863a499c2e980570436159c2c05289890e2d82943c2a704654a161558606a50711c41ee51efa1a63c748ddc15920f52dce5c28339167d0c762e9864b01660c74341867d08620d3c0034ae7895e064c5b9852f0a6210b40c991ba863b02cc9338d0f0bea174c32585650b0e085413586830cfa10bc196848b063a1b5c8f785e70be2172c3468ae6a4ff0644298526780b2024c2e9864b24ce36d43d080a9041e09c43c8927f0c3600a49b883a10bf600dc074812b031d49fe5ad864b016608543c891cb000e4904892524ba4963fea91fd19924e249fa588d23f162149fe09482fa95e30cec578526f93da280419c8a14973749bc9ec89d695cf2e6c5735267a4ce1e8293bc5830c860be293ac5830c8615942b382fd24e704a401b527185be0b8401b525f8742497a8f7d1ef0d051e8602c87a0a4cf499c5ad84631f9949be19e834113dd204e0138812a4db0aa411952678c96174c92b827124cb1a0c30d91efa3de001a92fc13324b92d4e245868296232d4c1a08b10831f063c0d9525d9a1a0bf416f8036a4b704cc17f52578ba64956325858324a718ec34151e9893a14e48f4524fa31a00dc09584c4863b493c18e8a7ca49f2eec18f8ac4863b0c744e94af586760cf457a524ba4964182926cee91fda0594856524b82a63bea921ca13168b0c5c4f54b05968a0d04582523f867a0cec57f5045a08a26e418b89bca473043c0888646a46f02a40da5235895e14c255fcac10a722afa841c6551869) (ReplayFast.packedGroup 6 0xd0e8fd80170982041c20a83430a56150220ac4150d9a05740ad8eee8d9b105474381751d2110560b98171244d0d0e3668107002e13042ac91fb0c9a10541ac80ef23f607e400b84c10ab2041c36680450de609740818343091a1db40ac815d179a3b723b6c6b7179a3a0a35bc35902e605c482a836300f6418435b81c10f011bce07787d50fb2028443d86c30d6a078c0e081bf1d1205cc83046cd820e005c26081f923f60d642a186f306da14ae00b805d05ee14aa1a1c0ef23f6005c26081071aee156423384bf03f20d6432683e50d9a0d0c1bd91bd1a72150c3c581bf03c60db4378876d25b200242a0478b87ca0dec8de878b1aee3a440ba850b1d0e1db42a0825f191a24923c5cd7702e605c40ac90550dde1db42a045438a8605cc0ac904a8a87150c742476d85ee1a748dc931d0c8d1b361f284159aee119c62a4343882a0f941ac86cd08960db41a186f38dde15062a0817325cd1bbe07780090eda1b0c06287808d9b35dc3414415882a05642a1c15d1dc91506761815d1cfd14ae4c18136882b412c74283ef20910d0e02e82f70afe1f22127c02f076d08fe349892283171a343498996830f11047dd4109a47204da083c0170982156408588cc808733041274017a3f604240b480170ab22a748e940178aae12ec28c810901de47ec0fc809b0372010c1ac8151031621a4045864d1a72005c74983611d1a070c035845d03c61bc437786df25b21c2c0518435020e39ec7dd81871d120a5c1448e970f7a11a462a418783a6250a083ce9302f6041c65188b4802f14644348d390976042407791fb03f2010c1ac818b011631346518017037a078c37886ef0dbe4b640838187014602841a1841500d608fc38544159e2214947864343882a3c5c22e8f0c847f095c141823f06863b7c2928eda8687093c11ec0310299005e07791fb10d23134084818b008607e404583591d463a7474f81c300d60dd40f186f30de21bbc96c8caf01420a0c12b8343002e079411e824f1d350d0e082814c83170594084d1fb013606e443481f90212062c1a1852b037a070c6b38c4d1f8514ae07791fb03f2026c0dc8109031600ec1ac81e30de64bcc03d434382b2155c54e81731f59062e0c588690ab239dc28c84bb1a72258473884d51cbe31347308da31946399c4b1410981de47ec04d81b910d207e41ac8109189a14ac28d85570686359c0f185410dde397c73b878b08ba13542a1868d12fd15061a183f1189a0f060ac8fb0868731341f28d391ce206260ac8fa8821321a41f28d3901de47ec04d81b903f20d6436681bd03c61bbc3c581091ce206242ac8da32016146c8ce900708b215020c4c55702e64022084c35901de07e48fd88690d9a06f40f186ef0f16026c0dc81090312062e2ab8a9d068506262ac8da31cee146c8ce845d0a8239ca084c10906b203bc0fc91fb10d21b340de81e30dde1e2c37886df013606e40c585591b46146c8ce81590782075c6ff814b020a06221e0c1bd1f5e3eac22e8540831721a42ab846703b62d0c2aa410986b203bc0fc91fb10d21b340de81e30de21b7c0c58108868739d4185c15d1cbd042670081090312148c8ce8dff0aae3794185418b80d60d6407781f923f621a436681bd03c61bc436f86ef07ca34e404d81b901162a746d1919d1ff237fc4be818b07821c2c1a189869bff37fc1f88e771ccf14947394dffa02a14948084a9d90d2155c0ec84c5094a052a2a0c525130a1a342a046cd87ca34e499741f983f22a741f2901b10d234e40d181a70d9a3f126b3c1c3037e3eba366c1a7189a0f9469c81591bfe3ea20fcca9d07ca406c4348d3901de47ec7ff819f034647940d3864d1ce239846268e5f037e14ac28d85571cee13546b383e51a7239c42ab8e7708ba01ac045835906c61a0c734844b03f21b4c91186cd013e150c3468bf883f30a0c14282871cce39940fc8254a65b0fe41f79074a03713042ac819f1b3e47ec0d1901b1ffd14ae2ac852b09893ffe8fd819f0346479454e83e50c9a4cb42ac850d098234e4998836918aa039423189429ff339b47fc83f11ffd4cc60d181a7265f39847e2cfbf07e23f12996c64d153a0f948fd819f034647942338c5506d140660e09018a62f0edc0198136a3cb03841a84c558d06112c8f24a9d8346067c8fd8a9d0982156462a812d1b3e233455051e59102040c24a501ba70a2a826d7c3232351315654e84c100ba067c8fd8c5500ba36ba7ccc3fd1a7136be0d1819f026e042c550cdaf15413a861ba8457079136be0b9815d1cf52a86750815920352a760d391fb0c9a0d7c341932d098a155c28c91fb10d2069c326931723ca2a7422581a70346067c7cc8aa10bae2efc7dd8dae95431a345504bbf81a2039424a4a9d8896007401983b70bb6174c3498bbf013e2a728f2c44b06be053c06880e503ae479424a532da3f6069c0d1819f097615642958e6102e63f0298bc869034e068c0cf91fb262e146c2ac84c5264214ac7cc4fbb88c63eea98bca950bae175454f809f17812a86550809f17853ee600e931686670b6c1994d67a65a359c6268fb8a65b0c440b88d67189a3982994c1d503294c860ec814e9f43059c6b347bd9f421ef4734531f9466027c4d74f999f3205647304d679aa6359a98ec57d0445029e0f48259014d4c5e01983b6a21f00d401982e306fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa223c37d088d25d601e897496d70b145b583ed058a19243278b9d02e235325cec64d0c9e0594643879a96d71924327832d0f4a358a5b4c1650f352c7614a92bc92eb2eec67743ed8c92193c162832d0c9e192416287a507da25d40858d1f137b05646b1497587da0b14327864912e9207e162864f0c921e9419681651ac51e6e324864f065a1e9467c43ed803a0b1c16283ec8c2f28f453384fd89fa29221f6d1ad16450afe4de82bf0c2e386470683ed07e2384c49c8c9c8c2f0afc16286490c9e47ec19686490c9e1e946f98df907e2325215fc9bd07ca18b431486490c9e0afc1628617064e1e946f8879b2346007c40f49bd8c92193c162832d137a0fdc16286490c9e2c724dec2c5137a2c8e324864f065a1e9464a4b1d8f4a37e2578c487076526f61f282c7010925d619687a51ac6059467c492d92ea049449649618d222452475c125024624ca455ca710d222832449c89312de141c4b048938a0213fc4af488f972e1a445c4488b867a2bc2441cb1d16d20ce45ce487596d62c8c19c8b9e90df26f47818a0a90bf1a4450548339aa635747d08e6302aa39f2043c0ff010d204607f80848ffb13fc8e947e5893e3d52229c133036d008e011885e820f176422940998936048c25a402399da041c04c80230d2a22dc3f2883310ea20443fe82411125026608384870d2a20443fe88b70fca224c447888b013221d2408c86f1021026612080990126025c04a809f1f023d4420d8181110514ae455852a90bf1f8408344538756114a42ac01b005a088241ec5190989008e42a8023012600bc015801b005a04e47c4813c8a4f106c8b885269043097412d8fda903f48a42d3480d8c72190c2d24809807617243ec86cf8d9e1aea3e9d0ad02b2413a3c7c663028a1e3a1a6c49d1d81041e08388368597217c7d942319ec242040d28fc6820f203445b8107103e1f4c404881101b2035c19c834d059608c466742cb81b222dc06b834d1022202419c80cd0126025c165481f9012204406c80d7019a024c04b81b7064a0bdc1a6880d06720b2e1658f1725d9041e45b86770cce3b5406b80db0aaa00ac0a580d906aa008c06681071022202441e880d1042207c19c88ea855b0ab41304dad8b263c521a1cdad0685394e72a8ebd1ca6096472b4ebd84b6097475e4f178126025c7bf4f119e5615c479b4ed58132025431b85349d7713041dc42cb9e220b2a72ace551d76097c76a4f11918e09fa57bc5d915ed3c3601a803305c53bbe2ec85809dcb175c3dc40cf8756033c58b4edf806612b476ec535265214ba76dc2bd232923a62ed83b111d13b1e13f8ec381f602da741c64b0c9e3a0a751c68d158d3a7e125836c9d3b1a345754e9b961e169a742c68d148d3a0e138821c8c47188c174481b903605a46bd4e7b865a37e273ad2d106d139a622280fd08c612523cac7950ae52b7656e80e89ccf307c3478c229cc3079c143822a888f111c1dd4e078822260607e844d130137fe1fe8e189917153c2ac479b8c9619343cd4add8a9a322a498c979024a24c23f5c11f0c9a193c3f5481b903637fc324864f0a12049456e481b89f2206c28484f910361924327812513a138062fd861a8fd706dc3f5481b8c9618b431486490c9a18bc40c8a3d103629142de85c10b66290c50c8a3f07aa13cc2d284ed03b211d42fd849101d137fe3268a389bcb19343414d9f89be183a6bbc5351b3e14ba3ddc01f0f75359e02a80bc9a73015401b812b017932be15381fa994700d49144c4985be0be25e6c5db042a36d25a6c5db0b052c361d584c28d570eec28c83b6850b19fc13d92a4841303d414281e9007e096415a86ab04112a8626e81fa92af07c44ab40f98c9a2d8a026c04d01f12a7602b8b60930f499c1be800692c721a4286894b80ba130a198c34105b60cc23edc49d0fb5232e23a86f08447232c11181a52109250e2ec85888223043408885309247127c70348cb834e088a45acbaf169a0d0458640c188be03023ecc0ed00f51f5615282548f9311941f0478b872215ca37bc62509b51bbe28d877e8d6f1adc88c917b0b2a461a35bc6b7222a163c88d46b78b2616448be46b58d6a06940d08f688d6b3d5c0d3908886870d0c79c45b78f86150601080808a573cf47e081a31fa90f9e7de81a31fa10d0e7e981a31f7d09b679b8f2d1e72117c0f3837107ce1d92111cf6503423d4a0f1c1e314ce29e42d88a6e83f3299c4e882051369078e0f18a650b6e29820f1c5b30b7a29b2083c8cb01d1031617b836c802f0d6432691fb03f2005c26081071aee10541a181330d0603142a081e306c61bbc2a141e381de47ec00b84c1020e07e41a181331aee19343418559018a1504022844b08ce0d641b48c5511020f941d382230bbe095c05086c30d6a078c0e081bf1d11088e0ac86b6818b112c2bf80c506d209cc4a540c5882a1564233805d01de0d641b1920b0a86088c12b85d704da14ac0f180c5037e1bc437b876d80761d8a37bce831d0207ac74b87b71d291bc615586028a5709b412b854301de1bc496c852b01420a14143803b1d8d088e2bf844b044600d41db848d0bbd14ae37b927b0a8603bc6244343a3f6005c2608107082a35dc0fc83590c9a0d0c12b86830bb614ac2a086f385ee1d22366c1e30d6a1c82295c0ef008a028436186b503c606ec0de81411541) (ReplayFast.packedGroup 6 0x73e012802b000203ac99240c382263c9c0e38025005600c40008f43039e03ac074846508ce118c79c8f3f1e761a2c29280c30ece15140bfc2551e5d030e2338f3f08c63cec29280c302fd073e7a181131e4e071c2068f2d00d2023414685a308d6108c95886bf25561c3426681cf1e722c041e68f3707ca014c6328e4c839f13340898f2700660094015800109d63cfc0e785230a4a3cec48d848509e91c36000814e88d70454089846108be116c79f8f391e76139c23545a38b163d0c0898f27038e10347968069051a00c412a8f2f03d60cbc2d1824d0b963cec19f8115022600cc012802b00021154230845f085a3cfc79c848509ce1f0a2d1c08d051a041438692cf0dca4e440c6845f08b6148c79c91c51e75166e2cd85a30c8d0d4e65c8cbb06a63d0c22f858b011a3d041f88b2d16a116660808cf8851b0a34141840d806248a21a9c59906a50a367968025052a3d0c000846905190e0e4908cf884930a5426a85951a5108f62398001053e008c490422d855600040fec36306a9079e14f932483cb0a4412441d9820202120ddc7f90e8d03261f2840d1e821ebc79b40019e52076479e800102ba3c92000c0c91e62000472681bb1e8208f479680d103ae092c79a8f2b235a0a4c0f38021045a08aa0ecc0c91e620004726840f102106ee383875d03ca3d040008e4d047a3cb41f2840f080a102c79e8f391e6e164c6e284d109a607f479f40c99e8200047268f29047a3cb40dd828701ee07941f2840f080a102c79e8f391e6e164c1b8930d019211743838f3f0eba07641e584d31e4908b62c5859323423ce20f2c00103ca39320fec1d91e490796068808480033d0400080f31e5100060f2823d1e5a06ec0008f390b260fc4986829311a63cd2000c23d1e5a2a8479f81e5037608b479d8091070600040fe8f4311a63cd43d4930515de3c942718f75006624d2577c29306121a84114858b00224f2c64f4383880607f2116c22d09023892116c383047a3cb407280e3197632e4577860f237a162c1168f3700820fdc03d86b12492376c79791c5094e167e6608254845b110471241e581ca03445508f3f08ba116479c8f3b070607941f283f71e6e1104969849483cb030c5508f3f08ba3ce40f286b108b23cec1c1807b03fa00e402084031e6e183c2208c4a8193032411e8f2d0b2611741168f3f03b2076c79283091e69079692480c9047a3cb42cf858b1bb608ac79781e501c609522cfc59f1e7e2a860ec86c891a7075c364cd4d1e51167e072853708b23cec577838308d6100c64781d1196508f611e86c91c9908f646980e3197632e400081fd1e8608dc11e859f1541234e071922901a2007c8d68f291a9a3932364c0d101c634f20fecf3d02e63ca2000cf411e5205cc79e86c90bc2038c0008f2d19a23c949148237047a07f42718e288d93117c230845b1e723cfc79d84031b3d000614a81bb19a23c9479480f300020f941f883f71e72234c79b468588e6027211ec23d245115062028541234117de18486850e0e1d742698dc485433cac7888d3a845f162c1508f2f05363cc41548f4300ce0a0c65e86c9045e17dc5bac60d1e8108be3458f3f0aae2dd4794400d8396019c184800b25624a049828011045d002e005800d1aa1354e141829b053a3cb479a81eb061234a6117923b1a5135360ac8f249a2305647264cf99c9a33460ac8f2898ff05640a48f2498cb0fc47a04ba98202100c7948e4d02e63cf2203cf29080e2dd60ae8f3c969716447a0492180da03fc074470b83820a2438547b7811e0a3c958428d850e0a3479893f31e5d1a661c186988f5b0dfc632476583b2052a3b0c5931e810de67978f2b1e6209e412c89ac867f023c1bc41978202065c1f28238832f2c747a0860d052a117c2ca87610f5a17dc38f810100da0abc98682bb03760cfc79a89210f6e3cfc3b2846706ea320c0cb8f3a8ec3165422f92ab260a0f2400a8076832f3cc4797828d03d6165411593050e3e3d0430681971e6a1d3c794419788be065c79f8f2901ee070c12841978ec2065c79447618b26023c306845f0ec22c7607b8f289243118449082508f6f07940f582b91e5d094630685910ec2023c0068f2f0f6e0a8c12b82508ec30a1c0348761244207940f582571ece3cba000c59100022c72490c1c31e510006000800d1241065e0df81bd1e4a3c9c0dc8196965b1c4c585cf27037a3ca2580c59506e2117c1e746cd96024d420bec17d06b607043664afb815206e257cc5d51a252a5e02d81388fdb1fb4642815f1a211fb60b8815b18fd088e11187ec916b22d45bd833916692a465968ba906722dd2544ca8916160d045a54a89867a0cec57c4a85916a0cf419d8afa95072a0c5428a8906822a5a541ca83150e0ce45484b7396e63ad4858815f20552dce6b0816102ee408a588cb1116e5333e0b0816d02e63e6a5cfc0d123592dae5b5825d04b23d2a5b5cf4704b640ca5b4c49d0a4d0fb66d8817102be409a15fc2c707da0afa40fc64b0c9e07c411043ed891a021215fc2bf058a2c8a15fc6490c9e0b1419682bf07da1924326864f058a1e948888b691ac50afe15f8b6b007e193432782c504ae2e7c07687d90d664b64050819f0276207c3cd481b89a6206a5cfc6490c9e0cb43d28cd0973b1924327832d0f4a3622223c0590c961934223413f80ba)) (q (ReplayFast.packedGroup 6 0x3cc47978f35163a1eda03bc5e1260616a48fd909d271a3d048fd8f111e5607649818f3908be3cdc1f4837107921d54967810100460004797837903d22c3c14d846308fa3cec167825703c900560289204801f002c0008c7f1e51003608181e6801700cc03f8f2503923ce400a8f270016115422e84571e7e3cec296842b1e5212040ec8d1080173ca400680c900163cfc00780c31e5a072479c807f1e4a019c146801d037e05649588e4d02ba4aac041400d81d6030c79681c91e7201fc792828d00ee02fc0898f430b2a003479a82a31e5e376c383875d196e2c0479d919d1e6d02fe07380eb01863cb40058f3f03923ce403f8f25020a02fc58e8f3104520a7c14c81471e863cbc36d85950375044e07580c31e5a01fc792828d020a0aac1528f351e5e072c1848b5e80ef03ac0618f2d00163cfc00a8f2700fe3c9414681050a5a3cec048807702263d0c1558f3503960612089c077002a3c9c0058f3f0a5a3cec29180eb01863cb40e48f3900fe3c941468595001a109c79a85cb05463cba03bc0e701d6002c79f807f1e4a041405f8b1d1e6208a414f8299028e3d0c79786d527ba01da075c00b1e7e072479c807f1e4a134c0fe40c3881a0adc14d8f31163a01fc79282a71e6a072c1174077802a3c9c0e48f390a4614b42a28f3a801f0094015800101d6105a005c03100163cb49358f3500163cb40898f31163a01fc79281cd006208d41179228801701fc792800b061201dc79a400b801e3cc40e48f3901863d0c2ca811500fe3c940e684d5051a041415d800b250101de0078f3103923ce40618f430b2a045403f8f2500020c1403b411583923ce403f8f25020a0a6414e8f2f1e6a0c2408a87b48187003c798829f0192030c79440c98062023c0bf40c3801e3cc414f81cf00fe3c940e681c91e721354146810525021b2c184822d1e69020e79e80c92409003e58e807f1e4a07340e48f3909aa0a343b08989001e0f3a00ac0831e6a005479880c300020d5a041c0151e620944796807f1e4a0c240414015802a3d0c03f8f250056000414f8383002a11a47a1408381862c74018818d010605fa0c6c07f1e4a009401580010541030e58e80151e860944796807f02f64adc79281c503923ce414681050002039c15582a51e6a3cbc184832f0186020c0c6845d0a463cfc2aa84ab261100561288f2d00fe3c940e281c91e720a342ca845f002a09247988b1d067e0c241268f34849300540e48f3904a23cb42ca807f1e4a0a6414e8f2f1e6a07ac6a983090492134c79f81fd8aae3cf200ac1c91e720944796859500fe3c940008015163a0aec7988309060a3cd403bc1fd1e6500560e48f3908be0944796859500fe3c940e2808d00ce0a3439c86d30ff21d7419f8077002a05141e7433f83923ce422f807f1e4a0714146808d04a23cb42ca86a08577072479c807f1e4a0414012802b000203ac074846708c63cfc3a68f3a84a3094415bc0310469020e03f8f25011a019c19780831e510a8622a859901d1094603f81c902f60944154840c84a34adc40685a50c820472126c29d05463cc47978b1d067d072603f8f25003a07247268407240908a603f8f25004a00ac000887b02063cd458783091e59072603f86c8822b48ec3a3411385361032061c6e3260a07ac184822880ff0a34082803302263c9c04680c3057609347a1829f05560a941548f311e6a3cbc7968b1d065e01a403f81151e720f3479f841f1e76072422c9250822b030c1268f4305523cb408a82a51e5e07ac146876104550456061824d1e860aa4796806902263c9c1558f35054a3cbc197829f1e622c7415d80e7011a0a3408280330dfe4c1436f85a3256101fe061824d1e860aa479682a51e5e07ac14f8f31163a0aac79a80e702263c9c08b8115051a32ec65c858b0b2e3ce4303807f0455093606182511e620a6414d8f2f1e5a093437f82a10b16376a150c24d0dfe030c1288f3105363cb414c8f2f03d60a8403b8f388543030c1288f3105363cb40898f27053a3cd414c8f2f065e04540738033013a139c79f8f410d1616445bd424d82263c9c06182511e620a7479a82991e5e0cbc14d8f2d03d60aec073828d020a00cc96786df049a06342e584f484a3045c08a8031197632e41288f2d05423ce42cd8234854309447968b1d054239340898f27022a045c146803106a608d2150c0c301a62212128c2bb0186044c793808d051a094479f846116963ca40348b1d0e7249ec19f8f2f0546108c79a4251963a0a34019801d0062094422f845b08d63ce479d858b09d61f0c3e7869907ca3cdc7268f410c1a0d1415086b924f61b1415b85c504ae1d12128c069163a0aec0898f27011a0a3439c927b04a23cd4794842396ea1d3a128cb1d04a23d0215dc1131615030e00080c306ae3cd2061c1131e4e041401880c305761b94242847508de108c79f448585761b9406181cf02263c9c2068f2d022e04540188cbb197212142c585971e7205fc303c1c7051a0414019832f067e168e0c6845709eb148c9548f3a890b181c06144239e760724197817e883f200c34243cd89d61a1215dc033022a045c06181131e4e071c046828d081a3cb403481cf084600ac012800108aa03a41e68f3f0e421c0c018841f1e523cc41ad82bb0c1218142c58ddb02fd0f3665d8cb908ba3ce42cb8ba91a69) (q (ReplayFast.packedGroup 6 0x7c42c1423184620b2a509d0c5212e068480242318462069c0d08f4e932b265490c8db914c9265653c8da9144d262604580911eb525fe4cc89850a7225fa3c1c41b0f0525de28c84ca92c74634264494186e225024adc68f18bd2546817906506b641324a0c06b08be4ab249bc68d0d26301a257c67d0c8e12bc2568036926329e44da82b1142524be86c90cd0b2a429a0bfc17f000d149e2b085e30a4d24b6260813a839724b40e281bf0396421a496c92d037a071c812492da032405a01ec07b0eb600f400047cf83a62522219c4330f9e2542490d179225a172c8b947f98ff246ba475c1c3039a40ba033c06700d24102469d1b113a523164cc868f132922e641080008b8b075c1b388e48853252408c80dd085249c22d1c5c50b45221631c86430b4d1a8e7b586a288eb12740c084748ebf13ec8e6875f07f51e2e2da855d0f1521765868641162d21064458b5c905b330413c424f8036093a412ce6d02c23e92405c09304f1200e475897b02422b5a3fcd2831b6510ce3e784328a7f023429284590a7d1f3e3e7895b068224da3f2c49f09851f6e6a391e28fb324c4091812115a91f4e2868b4e8f9f0cec19c89408f6b3f5c96e902e822b0e4c08a47af82f64caa3d4cfed215a0544827429385260a3c87d478795122a423b4c6390c6218fc322859e823304640cd44d7893a14e426b424d8b7209323b3c64d0fc910a62148ede8e1b00c438646d38c5a1b4a0fec66903f9089e92c82268ec30b14980475b80761f623a7c66925f11d3623788408ca719b4329431d8bae0c723a3c40f1a411d1624f89628e4318cc31d85fd0b5611cc33e91c50de2001a38ac5d716b51c3600e8ae68e0f196c8ea4703917220b237fc0f50eb1195e0ab92948ca7194c32b456d8ada2f3a190c32116891b961d38fb68dc7170470f46df86f60e1426446db80b6479a36ac137027601745b846d38c6a190c31d82a48d970a9c11b45118a2211aa364c5d71bc91b1e18b83390d411afe0f987d4888b175c162844506391a8616d8cd48893112485741178a36052c085811709891a665d583668d1717746f24679823e466a311c5032425181e28d85588bff477c26d45f7824e12e22f9c127035117366298181132d17162e28c690bde31ba2e2c5e50bd6319a2d1cc6d18ea178c63945998fa63ba22cbd0b720b6056477a45538aa649fa2bac48d0a4115b628585030a122f122a2c08f25bd150602e8eba8137026c5b58f488a5b158c7aa44f389e6042c91644f585b20bb2275ce6f0e29139e851903b02b23b22269c3231dd912ae19182f90c7219e2242c51b235111d620d87870b9911ae24f8b27098601741db803306f648b21cbc047072e1b1c0514457840a1e5c39386230ae911561c6811f1761111610e82210bae4e6a21cca7908571a3453d44278d261a3c53e442383b64c6a210cf6b0ada475c00f813683cf11b40f343cb87961034518409b81362dac818825f20850e1e1c383da883f007c0188138882f00c401a908b15ee0ee220ac10d0369103666183cb071e287a203c12f025215aa1e7c05d10150f3617b8c8687972f9466143c9925a048c0908ad0875b0ce41a08b8e870711642104379836a01540d943538a9a119427743458bae03e219fcaad042a044a182c21524b90aee02a8e34856f015405b42a5870e0f7a150c64f0cee0bc4323428d8c9e49c4933864684db2bd4583426584ca16c42dc8a1e84cb28842df8a60849b16d4532405180a2316c12685c10b763162126cc5b049a317a12dc54b24fd09463148633232d09362b78c5b243509262eb8af8848b00c400e821e847b2ab42c2422fa4e20bf2116c5850c860bf2114c3ad099107f62b491b683cf0df495441e583ca048c092892e83cb25dc0908ad2839f073c4b881211599073e09181251251020e0418f8b1ef609647c241c9932a048457440bf9fe602fc0e48fa302da3a1a0e4c16102ae39aa0ddcd4f037640b40af8eb6837705c40ad8e92832f192c6c0418d858a0d920c2c5d70bba12520bfc8cb048905be20d84390fb5051e20a8b72822b049c6a384b88227176c2c340eb84820cc2064c2d71cb5030e109813505f902d607e80b4817f23140b1817702dd020e041912104ba43aa041c25f04b6438a03fc445104a2d82028cbd70ed22f6c5f7400fa32e1252005d38d26f609fa000c001001e3932000c1010106162c03f8f3900a23d0c7a0802300da002c000846923f603a479b82a9054a0aac1f483711e5a3cbc79a89391bb63cf438385f70eba3c9442e83ca8107040403f8f391e82020c796859300a23d0c011806d0016000423491fb01d23cdc15282ab07d23cbc79a89391bb63cf438385f70eba3c9442e8dc48107014497e8f4280ff04040288f43047a3cc423980231e5201b400080e905060aa415282ab1e5a3cbc79a81eb00ee162c11593050e3e33847958405047101467a080510b16163c79c807782021502028d30323f624e479e805100ee09b47954077a6063ce422f8f4123f63cdc1f4837107921d6c3fc81d900a23cb4080806d0002065c79880771bb63cba03bd3c90532099423e82ce80a301442f98f2f1bc6371c79882791e5609644d74051a6063ce422f8f4123f63cdc1f4837107924aac03585e100463ca4036800b000216a403b805103e200dc2b485ff1e4a4dec9c6920b037e) (ReplayFast.packedGroup 6 0xcd24c1c22706d10cd669a868d13a624545008a77146e297c4db833514a517ee25089831db90b2e2e98d0f07624a3c84a80230ac619a44348bc9059631e400c854f0bf60d5c4c342cba12a174c2b18c0f0596086a1ebc8690fca0f5c2794d478bb246d26a1d2bf06ad34f63d081b8905710ac4158e3c996f186c9bd8cb6905720ac636866d179a34ee1948d82996f3e642d4433585ae0cd2415ccb718da425468785d31056084469c8cf90c66337a69cd37b1c0248a2415cc6d212a158c4154cb798da343c33682010ba632dc16292db0bf62604711827c996f31b42b1866918f24254687805f0c9620ac65b8487123e0ed44c3920b0e9d20ae8fe8487105534d634689ec974f1a445d343d98bf20f642d44cb78c9e008c40683d711451d9608587648afb192c2be8cb6873f0e7c7774d29a47204e2688c05700b606e267cc5631a860dec7bb418191fe27bc0c08a0899c30eac7774cd18cda3852661c48f0f19208e1b388230ab132f64a28549085910ae349842a997715942b38c4a993f038c06882ce8b87040c16745bb8b7619b46dd8a248b77170c2dd8a6c860b312c1824c65803a0ec464f928f0c96008c2c086410c7618d46324bdd989a2f7265cc23324da3dba415c5d31b2220ac2c14cb78976191a659ce4504f9327e01185890b060ec455647f98aca1fe2647c68d246a28a2606c5030a123032426c6951099320e20d90ce8dc700d4010821e8aa7129c2a945b38dc616cc3718a1e98ff12846bb4c798bf20f642d2481d8046207470080e898db1a34636447d88fa12440744821800220847e44c4b826a312a294c27b0a5209f2636cc6d1451239615f88e498e702b40dc4c6d8b8229a23f2c7450fc9252e4a584c498d31d1428687e5876e1f92632c6db09912f462858bd098b711941c34bb997ca16f45dc4c59821a066a625c12d006d301e2ac854b10252fbe3498695174d2f96349938897bb042c29544a989522c3a5edcbab144d12de24d84b726992f5e35087330e764caa5e7c50d0fc92f262868558978b0db41b38d83245e074c24381b506f22d825d5c68d14512a5605981b49117325c54a469999da1a642ac43ad90822c0c42083ad16812106420833911162c52351c6a3215d0cd612083348a53015c1104335883612740c083350a512ea602f8804971f026c0b08e5296f7044436a47ad85e21eb25bac4c900e212942518213041a00da5b9cfb90f590096331831300492dae78e815f20f52d7e90b836896bb2d8490b81b496b70ca41b64b4f8a8642a25a5c0fb05a5238e47180e8968b074c5df844f03692cb60e981b2883f107c17e4b2781a6125258ec5211c752a2607d80ba8033006454449638032258a257c019095d1b6e00c86da8d33006434c430580320c1211ec019047908be00c822e867f006419f44178032105a2b5c0190ad52c3e00c91b2880f0064203428d80320a323d6c0190f592c3600c914c801b00640064add80322b72585c0191db52c0600c8e74955b00645564afd803234e257bc01925a12ba600c9274955300647c1495d803248fa46ec019249d228e00c92709143006492f489b8032465243dc01924b9219600c8af690a300649e4482f8032320a413c01915511f8e00c87e29047006443d40cb8032032a40ec01923b1206600c919881d3006407448138032464a01bc019006d201600c918c8fff00648c747fd862e27623e8c5dd19bd1e561ca895c8c43188490a47038bba1ee2199c18101322bf419946f98bba02cc13f45b38b66288228ecbc923822f7226cc39d098507a6022825d03d202849b4875086ab0064097927285bb3a540b8902e83db057c0ad8eb881bb08542ed92768193176466f40738baa3792038c89b05f901be099889b152501b60998b011525018e2ea8cde80532c0417e402782720bf200ccd6f00320c4406e802900de01b43f691dc804b051416b84d88033006446e88128033006445f80190cf614744508027114612643e8801901ba01cc038806f00da018c43281450cc640ec8298e871ab6047c1aa8d0106ce36fc3b79023066e414439881ed01e60dc40208cd505ba31e200cc51d004e03741918c8d0032228c45088650192214200cc51d1032147406e8323191a147c00c8025027a01bc03687fd10391476409867b102619d441380dd0646204c372851d091a1c0c37c8823103a201441787ff0aba16c432f82d71d821e54392838d15d20baa452c6650ddd1c0e6b786f9004e1234451849d114a2c2c3818b6e961712346d0851b16e1237624688dc960319142624af982661322577cea92042058485441ef8dde146c0f7489b8c8a13220d8c0b9036120e62ed8de481bb037441c48979cfa055c73148958266132a06ec69101b9224605985dd050122362ed87b8911304cc26488618c8a0bea1f6c3ed1dd50d5601487b8860739f41f5902886030fb4745815b1d5d037e2eb8cde81bb0374346889a81bb225406f80dd00e601c4037889715de46fc44488bf111a2be43328355112221841e2830320be0c0481e4af9912a19dc44b4aef912e19ec44ac89511352ba608f84ca95cf15742d88572912b1a3c44a8311091a46fa56aca2714ce16d4537480d8c8618e431f86450b5643f44064ad185461da208dc11b03652a863bf86350b092a468b691670b96449a544c64d247212fc36d42cb8ace)))) (q (q (ReplayFast.packedGroup 6 0x2ac2718c559127a2efc23383691a4f483424a4c35853a2efc1ab49219a4e24841f58c34844738c411183110a4236e45f081469c63088c32783110cee18cc31c82f91c531a0c1b682730ebd2c36586837d04220ee2712c93d06d9350e1558d429c47289470fc68f1451249e5f389269bf7089c1b24dd780ba017c17f4d279e323b842e58f229a3b0ddc6eb4cf38a02294262acc5519a7119c2ac4bbd84462ef465f4b838c8218dc5c14cbf884e29e263fca5113d631fc0a2907498ff29441e28a6e927b040c49e46ad94a227ac53e86ad14b9315e17b84c90dbe18dc32083df07b63ddc073871698773ae400b8e5c986b46148bd85cb225d30c6690801500a601c2616cf8f002e42d25ffcc3d18a214e463a422989820e741144be3861e21ea5f0cd21002a0bfa5ecc645098d2ef628d8dae96ab4dec35382f91a4e0bfa59cc5e50bc630d22a0c5e517c217bc27d8c308447088c2138540966f053c97d930f01c6034407283690bd2003c1674b35828a29424c5ca35083629722a0ca7904470c8c111854111e619dc2fe8be70c72455417c82fb00b604e401983df229e371c957910c8a83088c1918db911e646a433b85fd0c6618e417c82fb002a016c09c803307be262c1da80c90a81262e679898b0bc6179461a8145166928e64ee81451471262e82c905107d2414a2cbc1230b2d088e1118a4e8b2f0e4c7188d1c84470c8c6dc8223127e051447989970bfa262c2f7905a84470c8c6dc82231a4223cc2fe8b7d0b2d249e5f18bf090e7039c9744223a3a2088c1b640dd924e21cc06e4b2f85f20bec02d91aa90e7239c191887309f246a2439c323197e23cc28f88731b7217f482a9153165e17ac59c814518752cbe5978145185d251e8a7910d0b264552111c2ff18fe4b3411140dd924e037447348738646334c6dc8b37242630da1decb55042a21cc17f40dd864603748d44247928e2fb206eca730a36290419188bf1c3e091c28d8bbd077a03743afc5c306d90ef662b8bff185a2f641de85b9071e1d7a5dec56f177a0ecc1329148848f146c1918e230bb2337c2fe8199048e37ea711c3230cee18e41288bcc9c3f0c8c4794e0d8cfa065a700c8910df20a642cf4df3875621326edc097012609fa277cb79128a151c2774dc58c961a0a672d0e900e20ec443d45738abe15cc7cf869e8187339410a80c3166243a41d888a2845308a417d4dbf91460be24aec14513511c2e38592989113222422983a112b932ee13f868705012e562fa8d2103712c5e246820095d319f406f4ad589161b224c4c639188921963468b948ff318e462283d111450f5e334849f0a1a0f5a1decc57078a2f620d8cce50bb6160c32181b0867f41ec97f930f1af906c685d8ae8831f053c62692ff01a206c2083c14d031e053a067cb17020e32ec06740c39a1a0cfc089864301850c1667285db251e0ef42c483b1060908a632282288cb7158c3fc45b38b662b5226bc65b09ad105e0168416873f0e7c43248a191422136229884c9057114c415486d862621b2386c0330e190e7e2b2839e8a2302344c443c38cce1442022c0450785103621a840c882f007c20b470b81ee1c2a0bec0f702f92bf60498afc81830a54060433f99ca0cfa4aec95d181d36ee5df814e90e701744394db9a5fe053417082fa9143114c45040b1804202c402e8e169b6745dc8c083eb1e4136c68b08eff07d6456a572c64505e62b926b0c9451c4a35826d4c7d50b51368602e83ba9b3f19a41ea849f0a1e48b260ecc1d10f12c3e327849f10d21d140968b0e95472a8c58d41e7a38a079c27b4ae595ca08a616f8c4b0452228a6bed01321a6059478e4d6f86821a8237bc1450dee335260ec3a90736312c402883c882b10540dc411b8cfe191c91c811a96cf14646b744ef8e2613ba551cc1d18422a8c0758b66909b04cc03784c9043221326b7c3290d311e4e28c813300da13144bb81b90c7a34f466f8afb0f2535862a385529abb344416ac27105a9170e1b3829d0b850e1601a83850ffd102620485588c470c643114d5b829a4bfc25284c49aa74bec1b34d518a322dde5b88b770942152440e839b0859353e2848b1a9a9b1a344cb4d398552180a69ac2cb08551b5608686d499ef457c77d916b21e23e4c8b2803f0b1e3bc2670d04f02c23ba2301c4690c0532ce1438d7c950b0ea402d84ca916b175c6598760901b2a1445a46318c62203265bc2db0e7d323e0998cf4804f00d40198021043e009a277ce2509dd31fe3e781d302820bea63cc66907aa143c24f84f319e9154e2a984a703263b2a636c5c506ce076c27b42cb891a0b2a190c66d064248ca622c64505c248b2607c2f905fe04bc4514bcd85f20bec1228a96883f0b7c20f4b83a1661ffa575c3af15d12af6659827a94ff049c67b42cb991e0b2c5d5498781ce48a2426c211100920ae09990e900da13142528818903b31fc5a145fb90d23dac3f245cd8d1a2cf2165c2cb085517062e68b82866b273453f8abd01d62baa165c66d05960cd45e683291b0638f219ac2cb0b820cd442645f98a9e2f2219ac82b0bae19340118345058a4b6c34185f909263b8c40e80070fc649640e985f50e6a1a3462242cb905631b416585d3251e425468780230422337c69c8c4b0c6621a467c42cba12a20ac2e98d0f0cda08042b18ce1059632dc2fc8fcd0bf6) (q (ReplayFast.packedGroup 6 0x8a211bc585045a159c2b2835484530c3c2ac8467092a03f40dc8415044704bc17b823c81f32a7417b81b880e7009c44a80710ada17a40398cdf089e26540dc80dd9e3a088c8694073804e22542b68071132a0f2c8ba407180e20374039832301f2174c08ec6770c661ee207cc071004e037403983231bae23cc07c83b307720db41b39191006a0df494388a881f30c8c229813324b608a417d8ac30c7e3b92039c0270a4204cc0dc820100b203e409981b308a601cc1ce8229176a4a2c10f8be281f304cc0d982010c9e3ee407c8ac31b9a490454640f9840204cc0dc80590f761c5494440dd9b5e01c4013820101ba04cc0368b6b09890376013820100e215b41d985e900c501c6038864f01ba0c8c479836d058208dc25540dd804e1484229813300de06e45ba8d11251101c60138699004e36bc100807105ee132c2b685e901be1b8c5de4071804e36bc327806f0ada17a466f8bdb11c201c417e86450c72190c44087c90c260da465785a680e3009c6d7806f0ada193c2f480df19be175409792ff092622045b0824906d2134c4c68618804f009c618823f004e0374038838b05ee0bc425284bb0d5a174c1d588191fc203e47b980e1000e4bec08e46ad80e20e2c06e89811f32121c56192db058a175c06f8d5904f91296038838b00be08fc17b80dd004e131431e84a300e63f841db438b80e208fc1878323004e343425284f909820bf467282df15ca2f6c329921f0b660534188838a8ca718c41bd8926894b129411f8323122e2f6a252c23f004e00a409a80dd0c9e34340a68071061e0c8c2f48073166a379406f80bd18960dec2f48fe118aa1294269938d0c330b2c7bc89b4894b17a430988810b5216cc269407181ba08fc1918311004e01c417b8c570992132c5c1863d094a13e40398fe1029a2f6c2d9838a8b374b7474a438b98fe194c3df407181ba08fc1878323004e1bdc03884f9098618dc31e86410946337c5ed84f90c261f0c2d285b31a3901c611f832317b6009c03880dd090e166c1c582bb0639166e013807117f212f406e864f0cfa155c44083690a62074c0a0438b8c9e0374013823f06462fe4243830f0dee01c409a80bd1dc62d5466f838b0c261f0c2ab888106d2186411285b30b3518662d4938d0b360b2c356459b9b66020c48c89210d1a2aba1c5c23f01ba193c013832317f23b8c0388135090e02f418786f7006a094c1c585b3046a155c25587c901064c9c6d9438b9a1a193c0388b55026a12f4179830f0dee0c8c188856b25ae0e2c32883bf0b36193c2558369066e1ab469a86190ce12fe611f80270646130c2518bbd9b5a2f6a5b5c63d0946017c03983b6954f3dcc0039259241e3912356c6ad14691bde55386f696ab4a941b180068d5b1ab453a4b3580e63f843dd4ab3966a27aa553c5d30ace161a37bc5d30b0e190c2b286f6930f1a3453444d39f2e44f487c907b04be134a493c6430c7218c47bb898707fd1e5e63f87970ca619c23cbc7c50dc21f043cb89271b1631aa493ca612312292206ec42b01b91efe33887c10f2e1a345348a771a3228da37bcc4b05f918663e287bf0dc21cc43bd83fb0c321bdc1c88a37145e1c1c51646f78dee292230cc9e30722276a06ec23f06222ef406e423f97c20db411f86190c9e12ac3af423f847e0be4322863f0c72193c5aa8caf06c908fe493823f0c9e252240cc3a1004620624aecbf9181214e45fe494989560db2493c6190ebd247614e82ce92332a9c55946afa59a0db230cc6af05f2186431f87d106da30d41b346af804e1abc10a864f090a16cc1a3868304e60db248bc50b19e5091e49382468d5f0db410a864f058a09cc47989951bd514ae29585910b26453a295d1050b1e443216ec2dd1d9a163c76942c983da05c40af90290b26407a111d2ff237503162158cbe804f088c06280270bea0c7420f8be11a420214188832305fa034416485210ada252412983690a563de419b8925122e247448c82cb0cb219c435786a089a725744ce40278446031426985210ada39542f4802700c60eca013c223018a134c290856d1c9a107c38a8b6b06d24bec5ed88e1004e0bcc8e94b6b818a134c5b582229cab031426985210ada17a411185d30b124a84321856505fa03249614e4d9b72051a687c6a724d60da25e3c05d1a512b4602e83b88b2f26b44d888f70b2e269a30cc761031a2b4417c40c5802a0312013c7c308ca0f846878026818b031430c83230a4215b45e3836925f6474a6d6c7c311c12f1e30c822306462dae290856d0bd22cde32788808c3303146dc8832818b088c32782f7018a0d9c90584ab890e1864341867d0dae22a216ec5911b59088e11184ab1caa2f820f6c1ed05b912ae1118b37178e39342558e2916d6395618880dc9c9b088c5e38b371b5e38a478e8b6b05ee39348094e299a6a29d259bc52106463bb429083230c9e19dc3198e28847f4dec905836484472cdc2fa82230cda15b42908d21002a4814042841f003a034c06880ff04aa065429582791ef208fa726c153067d2cde59b82230cda15b429085e90c9e03246c08e30966f088c33685210ada17a459b83b30896337a59bc2230cda148469a856d1e3a193c64b8b3711c241ec3e18033004204e40a9901296d736e45b59150967b00cc01081388c471a4c3468b3d0c4630fa71ac6930d1a) (ReplayFast.packedGroup 6 0x1c454842cb8d2648ac33887c10f8a1cec3b886e11546478c1fd839318810376191837680c3018412280670342040c06e834280c306840338363061e0c8c013864f07722ca417e841f0c720b846228bdb1a1e040c23291ff00c203760a480e3075d018617086451652018406e84290b660b2c8f743d788861a0a1dcc1a100ce0d0c18680e301a20ebe24382ce8687019c19180270c9e22044ca8bcf17b60ebc8f741a183420ee41eb83d906860fce59882150c862d321ecc4c125950f5e1dc8343042a35121dcc02703420ee41e0c50d07650b56271807980f20b5214dc29b03f50ee603381030646193c1a182c5001e2654231846508d21a0c1348bdb06ef2484473434380ce193c440893c85970ee416541a180ce193c62a80670646040c0d08465166e12520d0c1e717b5033e4c58a7480e329f44ff834113d5019e191807105ee019c1af83471a6a03841a883990342244a033c0cf0192019c1b4407986ee1ed2033c0cf00e20bdc19180270c9e482c4228cdf0fa226545ed8245240e0d0c03384cd0aae110c4a2819b05aa01e41bb90d7214e42ac868908f11d60a1c29f437782ca0f021a1c86907ad0b562cd8e7883cf23841bb8de91a39033e1b4807103ce0854327802705e2086405e8983061e084406782d5177e0d5c4398b2685ab174c94942cb8a0e142c4bc41e786460da40f38071041a0b544ca82f7004e21a444583b3040638dc16584f907e6138c3898b7901560d0a165c07106460bdc013836903ce083416a888b132a21a46be85070a16399a0f3c07105ee009c434836904060c8c12286e31c9e481c1ec81e7132a0fca0f3c4f906d221a4403894517b6485c1f982cb03ce0fdc1d98a750686262c35a900287e70ecc1aa43d986d201c4122920705ee009c434832317b60f5e1d791d28773284c1fa8d98875f142c12743438796242c482890f0efa242216ac493057222d2127c5071489033e2b180ce83cf366448940ab868636641f586b5000202ac0d18fbc819f263c254803681573f441f58fd280e3009c03880ab019217640678d470c7a18cc31d863f083e161c17e83af0272042c0f3800705720a12055c071004e193c16a886905fa08b420f863f0c860b846c092a119fa094c4348369066e481c3e78b791c6213e40558e53049e026a16ac071004e0b5428692cb213a161432086350aca0da49c2891b004e155c27b42d5804e01c427782f3061e0c8c1b493850cb60d4c95085850b062d3469892cb19fa19fc5e483a1161e4a0c46586cb07720b545ed43b9864638a42dd898b0d6e29ba16acc3b05aa47ba127c15302b22082055c9ab134e23dc4ce8333133d01c61918027015626541a3807119be1f44127850d083e2f6c129850d09f2165c2278082849f0c8c0558995068e01c43e88cdf004e0ee4434841f089e093a1dcc323015626541a380710fa2337c01383b907ad093e5ed82530106093c2cb43d7932a0da42ac93850a9e1534244844f111620bc8f78083049d0ee666f802708962f3a038c3230156265401380710a1a0ee417e82e107660da490383548773009c038850d064602ac1c5c99507660da49c28355879601ca038c0ab004e01c417e82e106d2481c97b83530a9e349a038c32301560d541d9899506d24e141e580711e1205848364355864602ac4ca80270bf22f3c3f2830d06f6260461d91ef11160b560b0932c8157121c055841f0646009c17282d509f21c5412983b306b2343c1aa874f079616cc1ce43558e2a094c1d9835906d2343c19b83cb073a16cc16583d9122627ac4ff8a45085a0ccc4a28a5c85ab02ac20f8323004e0b9416a82fd05c22f6c1ac8369240e4bdc2a7835705461c546e0835485ab02ac1d9832305aa14ec2f4834707e62f6a16ac2d506d1093e54c824e86ab0ecc1e5838b06aa0e7678490f722760824896438b9e0a44e487a820922550b5606f80ab0766107c1919385079601c415d8bdb04a60b541aac3f90596394c4da42d5a18a05cc784424f8a0e2a92055c487004e2f3c286832307ae11ac3dd85b30c66037c67e8253015508f601983b881bb19a43a7856b051902ae041921080e743146e48f0880e341a478281592181009e0388b95004d01c6013807100e6037419180ab06ce0db414e823d04e2419a11ec02700e60374191836d06ce0a7467681b503a6226a055c32306ce0db414e8ced181e00d415c86f9274602ac16740dd804e01cc19180dd06da0bfc6ae81b881bb009c097807306460d9c1b680710c9e037416a81b503a649141398e2481bb0c8c1b3836d05f218fc3dc8c47274606d2039c073004e03741b683670a4204cc9d181b281bb01cc013852101ba37cc01380730a42037409981b900e2193c4ca834723fd037601380730a4204cc0dc80dd109a030c3d040dd804e01cc2908133036606e418780710c9e26541a380dd00b21aac3dd823d0f222b0a11ec52102661b7c1c689950e260c4427c8a9317b6194c3cb40dd826601bc5ba8a9c80e736bc013869901ba08f4039802705ee0d5206ec0270d32009c036856d00e608f4038830f049e265406e835583722ed43d0424f8bb22baa11ec073004e193c114882b0ada17a411e823f8afe1a0a11ec02700e608a40d880711c6108a61d9824f0f7604cc0368ba9098901ce013869900e6009c44a856d0bd236f4013807300e2))) (q (ReplayFast.packedGroup 6 0x187c32a8a7f127517de3b885f711f51ea636e87950d1a2aea36ec7a90dba1e5447c46dd8f2a1ea432c87b51a6a1f1c33887c10ee212344e089bf071e1b723e3c7950a0a123475147a98f6a1ef43ca8d350a12123434686590ce21f043938b570ee225a44b6838f0f511ed63de87951a6a1a4c3e38b1b157224fc093922b1a9e19c43e087270ee21ed23e3c7bd19a21e543498e9d0d26353469a865916ae1c143e3885a8f7f1a4c3df47e581fe0a023dec7bd0f9f176c94881968f7b1d3c3de47bf9c3a273a3dec7bd151238f421587951a6a19b41948c2d21251ef671e87950cda2d6a3dac86b05d633fc58d47a9926635fc4bd479784da0eb41e2880c85ab0754074425585aa0adc06982548b33038c2cc47958f2a38f23c4c68d1c2a14243c447958d5e10aa3c4c6931842188449b474f8d1a1c7618c89ec8b7b16f453d438b8a0630fa02bc1b30372015c1c547158592280a2cdc59b1a411be64898a35013e26d22ccc0d10b311bde6008c4308363172371cb931766106c5d146e1a71a40fa36fcde306d11ad63c980268afb2284444882b109a0bc42be4305842a0c12329c65312de12744b846af891a009a2b0c55f0ac22982356c2351b8e3122355d2fb1519198615e88128ca7126c24c897c8c331864590865f1665186633086631865170e02793188b77428481c81591d89166e24791ac8b330b3c1b445979a1a367a2bbc55f0d3d14762b592d6885b1e2466d41419aee10b485780e5028214c21d7c1770a39088e1d7822287cf1ad41f380008aa315dc457855d18cd15063e481e68a7f000472881531e8914ae3de8fcb1d52054c81040f98ab2470c07c450ba1aa3c7c0ac907c89ef22e47ec44ef8aea1042269c6590c4106a60ef81a889773d7440e44ab97d62f0420d8bd289534e346d4425b84b603a2252c63907aa311223cccf722d111ae26083c088a70fbc8d1918488873fdc77b816521710f5e3418557088614ba0b8c3d71b6105ae0b58e6d02e23f3a0b5c16b02ce3ab2214c49304710fee4af879512c90f5e1eb8ef707e2455a1ebc3f707d23be20b1c17502c50f0659e8ad082ab1ea40aa816702b63e920aacfcf02aa40921dec1350595058e0b1902487733ff485e81651df90e2e1c581b88447088c85a815d20b10ebe111816302ea40ba181c303204d0e7689190ef04ba3e421c5c0b901a247ca1bbc0e723d90d5e8b6916307e23c02136c87504da0d0457a8b46868715045f484fb185e17ac61b42d59d8e09ea0bbc17705aa305a19dc68f174d0c3e4418b0506760cf457942d5871e0e4c600417787220e4c5fa415f82be05dc6704227844e08ba111d07b04464542165c80518390b2634b869117e1057e8308efb02be450a0bbc16302ee3a2214dc599053605c40ad8e88853740940af8eac853305cc0bb90b48493168c68b422f83da3bcc85a815920b1089e16e82c90a55088e0ad90d2804f009c0bfc08501a6034407f884e80e3005469082fc80c3167c13c402780e20184013869906da05fc31f82f926f6088c454417f80c20d9c1b6864f110205fc3e88c3482ff193c1b688810b8501c603080710c7e0be401388bf02fe08546c181fc82ff0184038863f05f219f4319863d004e1abc03191c51bf60d9c636923c80e301841b680711fc201c41628227004e018445b817f06ce2f3417a922f0b8a20ca113c06100e2193c17c86450c720a6c4a4417f8a1a208a038c06106da05fc3e88061004e22fc3278071077a01844ca83b30796452486281711e1105fe030875e80e314340d04063800e179c113937b00f90186013806100c601c4243817f037e0d8c00382238cfa4714319863d0aae487427b8713036906fe1cc81bd06d2120c6a187f0837b06f40df8351244a0d820bfc3990cfa18cc31e85590192122423c854f02fe001c2f3882f0de20d8c21784830b961fc40de819883fb26541a3407180c619f4319863d00c20c8c0138071000e483c4398993092a08041d98067879614ea031c061004e193c03380630fa207f408183d723fe0b3c4a28415036a038c8f941fd80ce018466f91f9004e01840338cdf06d2018c5a281291c09019e191806100ce07f4100893d036308540d841fd80ce01843278683110207f40dc8275127907f6327802700c2019c4408683025e311c5f982c3092a118c5df8551159d06862ac8103110203e6233849480cf0184013864f00ce03e41b486831fc2065c5a2857f0342088c0d941a1804e264c8458369239604bc554894503f903e60338061004e06841b481b3032e2cb407c822385fa18e46b08c8083430184033830f0252088a033c061004e019c1e0822880cf0184013830f0c9e1a0c0d085df00ce06e457d8c7304ee39a4007822f05fa190c232908280cf0c8c013806100ce06841c541fd825204bc5ae41a18c9e0c8c030802700ce1a0c1b4830f06b20b94249847f1b9a184c124822503a60d5c15380f9034216cc0fe906b110a101c17e41a187960e72033c49f15f10186191802700ce0d8c030863d0c6619f40038071000e19f48e28bdb088214f406ec53b07d20d1a064d1c5245a00cc83c40719c2200cc21840618c9e068438e81a1019206843e880610342019c013864f02060f5c24382cf05320a7c286894506462f6c4ca84f90622009c06e83bf00e20b2c08f82d480e3019c1b1832311ce) (q (ReplayFast.packedGroup 6 0xd3c2fe8247075a45ac800816d1e0102d6013832b05ee02d42ed8b58816b015c97f82f70c9e02d40c192ca816b009c166811f0bfa014c1c683ab097e03e4985817b016a044c285811b8a02241c516843f1351044e5be81130a0247bc3068b4e82272ce452640b5823e268c480843f142d015e013832b0c9e11d408980b50b0a19cc11b8dbd0f72086410882f10af6046c2578056816b11d4013832b0c9e1614339885b045a0bc4425864f054a08b410882190226009c0e580b50d06060c2bd8bbf054212bc344834f01560ee62198170839717f40138113059a193c152822d042208646e382470306393c3418bbf0aae15ec0a782a1095e1a2436b834f075a14440e583b922da444c89a8f010eae458a2c2c027065616145a48d908b0b162400a85410bfa009c23a8589043208444028247069e1612402c805098d162623a822c8b0b0eb4447916a88eb0bdc11b82f71a420bcc013832b0c9e21f433985890b0a250c84982a50bb619042ad85650ace359c2fe82cd0aae201c297882304a60d3c23a8171150620342dc808288eb091c23a487d85ee009c550832a90f306740dc411396620854321811290eb474c5c48ccf1126077c44b486593ae0514503447593e2285c50d8a23120211d450e485b9a420054029822c9007243c47e890911ee240c67d88fa8f5b193c3d6418b8316231222ed10508ba442a0f2c1e5100617ac1e4484f83c60d1a426c3c5013e3e522c3c587109a21e22c3c5db0ace083c2c3484d8c8223a44024831862219dc3d24823949e29ec5368a2516fa306452d482194ca20763478a689033477c8f14659a51644921f1c65907c5202e30185a48ce31a3c33847f5954a049c49241fd83fa1a2a3e9ca7b0d22284227dca4f09f629ca3e6c68f0d2e28523e2c68f148d1c765298a710e3a29da3e0ca050726280a3c4c9b3040a273a39dc0011172097c7f5430186220c02393cb850d1e2e0238ec5b509f7126427d8f068ce330241ca8c228c4328941c98a42812f025c40545fb833638f22bcc7270e7615e218ac621036907ce9bf875a83371d3c69a81f3004e12340cd81f3062a1ad43c4431583e60b2e240802683e734d4608819b0cda15bc18a82cb0c9a17ec2ee81f30c46120438e41f381660b1418e8d0703e6195411045fb833619b42fd86708f6b112c226911e8e3b1a0c90281fc8ce319b4194875e8cb33594241462382624692310c10d177518763198b98859718740cd83150cda15bc1658621016606d40ea8ced1616341c1b482a3113518865da855909021d1c0fe919708af0ca46fc42cb8c3a0c5433682cb09021ed464b42cb8c3a0b2c30e88da85970b2c3e084571c691876243831485971a34338865905962a1a2fdc3291789170601a8d54862b0c542154579a69a19e49a845058f224aca18fd38511b206ca12dc4a104b50c563368d3b0ade0874014419b8336121c21542cb840a18720cdc56f0596066c2fd42cb83360c7c49b419b9c7a34d4346871d062a009c26c85050a322a140cd820d10fa0b2a0cdc505062a009c26c85190d1a1a4c72782450d5e265c71a809f0af217040cd8f5e8af31f4c5a18d5b05ee188a282c82106290c7e35783159a6a0c7c18a8505063e1364101857905ae1a346738c028af31a3458c4505863e1a34565431f9a6a38f4346831f0d1a141426c85790856087416283450bae379431e8aa70e9213222bcc4d9040615e452345058d1a1364101866d043a14144e687f50db21f1445984d9058a20c42eb83450ce2379427c863d154e130a282c66d116620c456b8621091a2b1c2828ad684ab095465d47c78a722da22fdc69510c9136626c8e3c862b270418a89da8aab14342fd44d98e9e00a2251c4c512964c5c261447189461362145c67d238a001c23881db0aaa137c14e828b06c6008c41146a38cfa120436b800708f61f32236c46d0d451ef62538cbc839f067c0e747959d061a0a3c9cb7b1685142628481b48b7b2b3c13a86828a1306e4086921689a70b5c16c89d4805334d43468509005210ac53b8a370bae0c746f28345033a1f1c52f402980521a3451b84d3148d15e617283950af21e7c382879480531a3401482e50a120cd43368d3b0f79096e676854904b500a640c80270d1a0cd42de80290f2612343c4881c8fc326340da45bd891a16f453440299032009c346866d0d5e21346868519005235440cd8693126e239c3f08c530b820ef420d803508624262426c819103a208635787898cda1a4c9158788903b1a3419a87bd0d5e2066284866d1a7622ca3d8c0d30f620da23e3c6d70836179a281cd3d09950e2e281848d07151e5640182ee8a1334d43ca850889a7134c4f64509866a19b4194868d14d2274c8d890ec89a7142426947bf872a0e445e547bd8d2631823dac5051c291ea615583688ee308144d746dd82a640a212ac05504a9140e2818bd08cab04c40dc461f8a6a4c1c29845f7a51a001a2e6c68f13a50cd63ca833524ae1efa19ac33524ae1a4c2e64335866a17dc3ca84f91c7a4e1c34c43358c960cd42ed861e866b34d43ca92570cb219c42fb87c10d261cec19a873b0e4e21ac08f81b302f6304c99589fb18e20904558461f8d0618ec5a645f78e9e17dc3de8e848bef17dc28286dd0f6a1a342468b148bef1ea436e87b5212a34d42fb838d212517de2fb87c10ce2) (ReplayFast.packedGroup 6 0xcac332806d00ae020c178811303620054013864f01360464341844f0155044e3278b830c8e15a432788450c8e080c013811902262d8c1c48ae9048a3b740ca80e51b29046600a8027013638dc055c0ab0e2604b2089c4f9075a08f43488bdf17da2f2c11b877d17a9020e0418027065601b40f740df81ce07ea04dc34f0771020e03680450106230431882fc8107011404186311f3201b404182e100ae19140228027065618c43078edd0232053405e809b01be009c27c864f03021a0c2278079022608c41f38cc71b3106061a78157879601e42218787173616fc53d40df85c21914318860f1dba046406f864f108a009c1a78dc10796110c1f38432825b0d3c0c040bd8cca08b467c841724520aa407383ff1955026e02b806d008a020c3188f99004e0eb427c82e10c8a18c43078edd047a0b2401383ad05c21914318860f1dba04641a7864f108a072c66580df017a16b405d408385fa01b6013832b008a0bcc036864f0cca020c04d87b918b6306c3098d388137193c320840701b207ea041c0710046101a038c64f0c8e0e147bb406d80464bfc17b82f3004e0cac022866500ae020c0368d0d026a1472036c46b09f2348433280270c9e107c59e806d013601c43e186830ffe191c2ad81570fa20f5c096926b030305c40d08432825b16a42f081130302077c096418193ae27bc50789a1030232da096c30310ca04b434b862114c906861a781710f0e0c3c5cd8393025a28520abc41f167a1f0c15d85df095209e2096c07303be030a089c653122224144858887121d030e85f83f11d5d01c6013864f00e21a0a04dcb3d083e11ac69080270c9e211459b86830bae359c3e186130b524e34935817104da2a0c096809a81070bdc061909c80db009c036871480e30b3464d8103034101b6327884508d6107c6908027069e0eb4249847f0d06220415d81851346094c04187fb0225015e013832b0cba011601380450c7e01c41a7800708260d2c3cb8088808b008c022806d004e0cac02b82f70c9e373410c405780da0bc40228057004e0cac32781570ce6079c02f837f23220eda0f3c51b0c9e0a9400a8027047e08a20e5c3fb0885055e03680270656011402b81572322037c561415780da0bdc265806d05ee0054013804500ae193c4228541075a0d3c0ab8713029e034472281cb1996224a0abc3ad069e055a0e5d15919920fea036c0270656091c0e5851b00d9072e12380270656079c69080530a36072a0f3c247004e0cac0f78045090e015c1148247004e0cac28d87c903ce1eec7dc80df0c9e04d44408aa9046a37046ad84bb18b2094c1a78803049a3de45418cd8849b14045c789a8848f0764114804500ae009c327884507661f2411fc34f02e22e6c534871d148d08f65818b41170e254c1998b8a82af492c412816d02ae3a2211bcbdf0f7e2f0a114c02714061a4451440f985e2193c10680f90ce6465c5b940f98c9e465c114404581f2015c0228027065608dc327868303de0ecc22881b8846f193c1798133079e0ecc225861c808b03e402b80270656011417b81298f7204a410cc7b90372113c54e412984ee06e2022c027172a04a402282fd05c205343e4824c808b01bc5ca812925fe08dc02241a181ce0612096cb9b028a27b2022c12904222e5403780270656193c17992ff0a8219cc15287b9008a1b2c0b8830f0f0e0e4c0394045842201bc5ca85571b6623ac01382cd00e60f2c206823f089e0d3c0228170825301bc0138129075a0d3c3e885fd048e0f2c8ae4129804e0b3409682fd05c20534094412d804e0b3497f8129934628944ec8a031436099415891828227394c1ce8cc721b903e602b81b1042204a402980f902260c2408dc01d0479044e01381ef065503e6013832b25fe0f04235812d01f2014c108864f0d1606842fe811323de114c79140f988d60f0425f805d023e014c108838d0f72112c3dd80f9155214d40bd811b23dd04a602b8129043109361a7817100f209344064309829a01e210cc219036108de3e8821106a908660138211043101162dd8237008908fe3e08a0a846f25441ad81591dcd08664fc87cd09f62082022d0ab219a429c0228f70842309341328a6c8253009c195851b00ae04a4013832b0422086411b87d1002a009c6dd8874846f00540138245087d08666fb84c68423009c0c1832a83972f6417e41298252348459e83df03ce06c601387148253009c6fe832a816b18dc3774057804e0cac7da8057243e014c013832b016a04a433981b11b7a15f484591cb046a05343d685fd069e094c0e5834306ae20341368b9b078a27b488b830920ed04a60948057004e0cac0c1857f0f71060e8f582fc825302d44158057004e0bdc09481b1073e014c20b921f04a6072c10887a1046d02d602b80b501860fcc02b80b5004e0cac06186730c9e146c11f821905e2060c48f423f804e17f490f8053082e0d3c12981cb06860d5c219880d061e09b409188f483970d3c16685fd048e0eb44d190f32252096489a40c38c9e060c1ec40b580ae02d40e582150bb6030c20f89811975072e02b864f047e072a21fc14d10e9072e013832b00ae02d40f782cd0bfa487c029834f039626040c3841704a608447bc8a8308f108461a785fd172e08445cd835686871f345be4237859a422c1298f79240108461a18b968397))))) (q (q (q (ReplayFast.packedGroup 6 0xdc404681c301e6019487f828925624aac1e384cd0299024e597813a8023075c071845d2216070c079806500220be40cf9101212202341b381b526ce43fc1ad870a8023075c0cf80e32216070c08580f3043e053403a8ce922064404848845d220a01946d28da7099a137427280931efa167c008405d80ea0ae201bc0750e26139a009c0131efa18e403a817322120b2488581c302ca3f9c273810b01e60ae49c2871325fe24d4071910121221334882845d034600dc2a981e907ca33a48ce805d0982441c09e8525004e27844fb8339141107a684891010126440c02e84c1027a0bd486d81e90ed243ea049d091220200ec045910b00ca0b4c0518863220e1d5495592d90f6e4ac405090fb05120a5c12b90ff221a18541674037a20a01d46d28da7006e440c6748371078e1d7435d875a806f190c31c84c1178d004e321863900ea05cc88482c92216070c0b28fe709ce042c07980651b4a369c02a82b903ae074484892ff126a004c69484c10a1e352c6748bda8027117488284cd011a440402a809305a636946d3819f002207fc01b836f00260f1c95592b105120a5c87f910d194e099c1b382d0802736946d383e519d21e8422682308023441404690fb052620a43db873900260044955870f0ea20f1c12b87a119d10b2685182c91d910b4e08080d105710b26273816509c21d947f342b9a1463b242738165061a3f9a156cd0b1a121a0a155c2ad26710476191811c854b224435f8d068543241409089c2810f18ec47685db169a16041d2844d0542020404380d305ce09f2150c44100c50a560de83988523176c32580b3232e18ec94d858084db348c8fa4265842a2d4c1f9805d1a89094e9328682849b21a422a8bce848f0ca46c440eb85b603ac1a0873d0e323352122c1e322a9090e18e8d11088908fe6e78d11047e1964110423f8a0a087211ec92b0bf61f6211bc3131389028e1b9843707061c2405142319b9a2efa10fc4c1177507ae0a281ea84370f943e441eb87ca1f2483a92ff261e433480681651e25066639d84f68303007c46740dd8fea2a0203ec21d03f2366a035cd11043500be0108033005e00d433e8003240a0664035860904621064034807d000e179c454834f241e21cc15c92170122120c1ac80271c060a148fe825701ba0aac3f188d10bda49e4972845924f9037633f861a80fb0084019803508260372035c06b0e4201ac0cc8021240a00cc01a8181115201f406ecaa901ba02220c0c021240a01ac20c85f1052a01a401a84830302001c2f3834f0572116c013842f050a0e6497281eb0b9647f40de82570a8906062f884190cfa18ec31991c50b5e06041a3406b8042481433e8033006a4e34353926b245210bc24184250696001c07180e705524bac2098aa923ea4f042f880890a760d4421a806b08be39a40e38dc306b906660109205006a0664512863b0c660d1c10f87210be2169c5f3421f8d4e48a424182a90c1a17c20cccbab0c66066433b8a26833327c40109205006a087c11884190cfa18ec319823724c61a1c454807d069610bc8e28089075a0cbc2d58593058a06641208a9a846f0084902867d0cfe00cc01780350c361f5421789d9144628a450e82410682268c1a5827d241e485c3f1921d0e6908c633f86a7257248a210fc021240a0d1a10cc715004e26fc10bc31313b1083e2ef87b883f7127429c871a83cf323450d41cb8fbe286a0c6c129031906de16c81b70cf21cfa0dbc24112e64d320d8c665008a19da0c1c33b18c105d610b820f006d059e86f853082530cac01383288233023c148894080ef059c094832b06d2059c09483290656009c9a5824b05fa24e408c80711312129403b41678252060c0ba816703420dac07f91ad009e24e47fd41a18642490a0c1c939228605a40ae8fed262a413a094c1010252060c8d6804f1fda05a449c9142830704a40ba8167030646b40278155025a3fea0c1c12901a2060c09681550a3e34820c1c15b02ea059c830830d1ff50606306859114d9055e0dc81b5021a4c42094c1290a3e1454042804526920c92094cc8d025201c46618118825b01c428b8085240a034400e8148825302149028d2101a200740a48119823205440ae8ffa82333e940b49060822718fc17e40f992b2027c71740df82ba058475c40c381860fa41fb8eb0817b081443f409b87aa19a427940838d22280a038c14d029e00745cf405781c6015a037d1d3199e01bc32b81691cf901be667830b1cc501b63478a5280af03441694045804e0cac022866500ae18ec1a780070c1e306c2d5846f0552328c95d4057804e0cac022866500da015c037857d0ac6026c05e818280df01b4013832b00ae06dc022808300de06dc33282f101be017c07c821f048607dc03840df8992190404d406f952601bc68682df0c620dec01b80590ca9020e013832b010601b40948056810701b4013832b008a199432782fd0c8a190c318808306f63ddc06f83da810708a402b8027065601b45ca82fd05c205343dc834f01060bf41708b95004e47e40a681568107009c1a791910796020c055cb9b24dd020e77b905d02b242e202bc027065601b402280830136158c0f7805681370bc4332864f054201c45c1871701ce0e1a02bc08305e2009c19580450cca193c453808305e2009c19580450cca193c62d8045004e) (ReplayFast.packedGroup 6 0xf2201ec003191a123431a81f7239e121c325863b0c86247c02c91cb0aca4b0c2b186d31ee619b4097856f017600f403c40bb991a053201ec94d0c1202ec06183f1007a1b3c2e440c3a192056483840bb9d6639cc0a88e8e813334046bf838f1435000e246820101f2026424381bb035a000c0908ac88007121c24680f9037612ac05d85d303da018c5e4928f0f86156404c812f000606a4731892d018506a60dd81ed091a018c2e98493090e319405b855901f206b40ef86e303ee0f640d441f78ba61bf2001c5d30c96000c34141ed81f20264097813b0fb20d7c7f041bb825e174c2438d2b0bce37120d6c991130a106c4b540bb825e02ea0d4c017000103e609780f8813304bc04c80f99a6a02ee1a38fe08133123410080270026018c24385d301320c142ac8dc10a1a0cac1a78b111f1a02ec8a24099804e09940d484f912b238bc3a088b1024602643ba87791c1e22ec07c86e70dda106c0d6843d03be0e3c5c641a99a5637040d481ed03ee06ec5e0850717e907de60a850717a507b64b3850712f106ee1278a9f17d62e340ef809f08363db20d4c95903522f4c5f58bc1171a077c64141a9948a38bc1c78741093612cc3ba87f71c1d04e694e8582825f123421491fb212502ee4bf8919013e2572031c48700c6430c92381db000e3f82031c5d30c96494c2498487004604bc646848d040202ec86185d30c96160c11c8062825f124c646854d0a9e209c58b84870ba6192c097406380c61a0a097c253105e2af2088c64b0a59041e4dc899d040a278a06dc8d314d102fe0fc8d88806b07e48764019a5fe041a009c019191a004c608923113a1004e00c8c8d03420c44013851300260bec17f82e113123a7c1e888b7017e228c0a482130b8a0db2009c019191a0684013851300260c4406d8e9f0d3a00d40a340db991a0684013848d0902136465f40358622042c59788cd258d00660d484f9006a036c00981390e9e0064097831113d629445598a7d148a198c24c8cdb0ea61dbc29b85390ef6297426d83bf0c620bec17c8111152d06a601a80db00261d3c09789eb14a229140adcdd30ea500d609c815b062236e40138519006a04d42cd814682731d3c06d8139062627420b8cd5b1e9904e63a780db13d5006600c80db027230444f5413981b6056c01380190e9e2cfc24682c88033036c0ad831106260c64537861913a22acc41b80271b721ab43358139003200d6430883c8033146409a83bd0b3600d41b087a71b7e07dc00c413981b60c64009831313a229f40ad83111b72009c5288ab3025e291424c812319b613fc3a9876f0a6e14e43bd8a5d09b60efc0b881110272375c3478a79009e13ba0b8cfb10b263e72097c8fb0632244a06dc01301b623ec188848502b619ec01380db11e6276433b86510c6e46a427c89b913be27944ee89ed19b60f1424c876f0ef21dec3768d8723d2136c29b812f13c1036e188815b0cf6009c18989bf00260c44242815b0cf6009c33b8651235213e4479831311f2272c11b80db1385056e0098311034219ec8d484850cee199427c86370ca2056c18b88ff140e2834502886505a2336c1e284990bfd056e4ec89df11f627944ee89ed13ae336c1e281230ede1de43bd86ed25c6135c0d485371c8e2782097c15b0a6205ec2f940db8932336c0a283c50bfd004e18882e7034219ec168831105ce068433d801301a604bc11c8c8d01c6053c06d86770cca0f8431991a90aae12140f68833037605c43dc86ad043227942dc82270c2627a210cc311062e28342dc82270c2628420b8c171190e064c10c8317157e2b1210ccab5157614e455b417185ca0c4c18d8c87160e2c4c0c98539161104be17381a1062219dc31c82f92089004e06d82e703420c44646867b2352121433b834f0cca0f8431c86370aae18740098095059a0344080849311c6411410c810d025e0be48f980ab0a5e2c340b842cd81b60c4417381a10cf646a433b861d00261c4c04a8c8d090a18cc1a7866507c218e407482f103721d1c1668219177e176416d42cd83420b3416880ab02e10bc618881af05f64112009c1b506f203f400942e786220d9c1b6829d19da1a6406d8103127223440748bc50ebe074c0da8a9504e209d424a92550c3a100c33d82e70c76213c90485a485cf1fb434140db81b60c4407282dfa47a0d9a16dc21103d9036e06d80e5034232341bb814f06220b4e055829a81b7039c06d80e51026035404242d18ffa280a166d1911f6a0eca164c68f14f10ae60268156852717d40ab4289862246a40d041678e264c840b3426784ce1a4c1338bef065a1e941448789043a43b2144cbb904cf0b34498821d03f21e9487241ff89a60baa0f4c9b514ea27fc0fc8c3913a1068e0b28ff4830b0db448e8366814712448d64093802235ac4a3405d81a60a7c74d40379a6a299a009c44f030a2d82008d0a305a600447648013207605443c68fe68027004476480131fce05a4884840f05a60212009c0111d920b4c391401180ea05940b984e71fce44240858935002601d40b991090592442c0b28fe709ce042c079910508ba00dc848805d0022024c25884c11b46440c674804106e207a409b8f6b00aa3df40d180a3072e441c21a843083d301040eb9101212202340e1810b01e6019417c81e9259a17149c58f7d04ae0a4c0d1926083d3)) (q (ReplayFast.packedGroup 6 0x67c1ac8e9101e6081c13a8f4d01421e043614207827234bc3dc418f807246b4748803f007640dc1388f4c81df04e411291a900da133419189b913c6063c13d8d2f04d20da40778207206e09cc3dc4269827246a40368323137209ec69784cd044a063c3248dcd1a86279c4f681a90bca41f2077c139235201b419189b904f640ac69784cd044a063c12b819f06b20da45469061035207043dc827504d23d3482380ef01420a3c35e8743069109ee266831121be4bfc26289d51a9227720c7c21d020e40dc0a68143803a063a09cd1a9064633b409c821d0286034c06880d516024b542ac4143a3520c8c09c8dcf043a080c03681451372050c18886490ed617a403783cd1bca1e440da827302f60da419b92f113a904e603691a9028a0c8c67682250ab2334c176827b02720da454682bd092a301c8e381ec827346a4191806d028a26e40a184cd06c6076c150924713aa0674056870d027204f403742ed8ab2034c08192d506d109ee0a28143020e35e484f878d02a20b82120c76d1e99089632491a9064609ec5b2919705da46440d4821d0f7201b4266801906220b9c11282410cc6051481b904705e2266c4d389ad1362134c435855f0e561c9434f86d9092e15cc39b917e85e309742278f4c848308744f389d5133a041c12090e0844b0894951836885db46a4258832300da133400c827b0c922d948cb82e705c235cc24084890f6a1e346d6808285cf047c43c929685c308747d68fe3028a041a13dcdbd0f4609b2036c06d05c246a41918859138a277c16b83110cba292c526848d010609ec7728fe1135229242da918a85c3216403682e1091a286a170d1a910b20b8452489df00da1974525831106462714483812110d61cac36c878b090e28b2170c00300db06a442c806c84a7094c538403d829a00f400e8ec285b70f7c90f8d3685a3014c69084ca859b1b2c36f42c99ae60c543d342b1833a170c0dc42a18fc209e214bc19d0ed60a0213dc26d172a00649a7426d972a17a2132cdcf079909860a283c50a02086c83992ff2011094e48a8a6910da21dc573424f9d56273211dc02f24cd08de349868d071508a68378f0b02b2431a113ccf5036631344bb851903590866748903f0802164c83942178c2206a2109cfe902a2059481f8ecf0e264d8a108c49f09e5082e72c8515008908068138eaf02a63f420ffc3b307960c041f641f78542048c09288f883db27b44ed89e113ca2cac4f385ef0f8d02d605a802712c223fa05ac51b03da000c05a84a283db06a4347891483d71a5c0d441e79392272c2da83c503d626e20e5c67d04d9071e1f2821083770e9c2c341b78d6a2d9a0d4c1a90fa5045e28d855916da2efc78790cb022e4b120d4ca7b03521a3453c41a9837606a40db41bb8a36147c5218027139e071c18989e8836f293c0db869906220c8c4e781c7148607bc08f8a7b139e27a416b89fd03fe0d043c741b7887206ec21c81b7023e27a4189886b0e4a1cc416b81a9149e335453d834113f9071e4f482d71cb606a452741b793d2244464681b7037703c44e741b7949e21b439686fb19b6290c28d8d5b099606b68fd806e8353323421c40f1864619ec01340839452020c4f881a9143608a44df8bdb0c92085c0d680f10006121c32e8a23142e28842b085ef0f8e06dc50e89a30cfa37320d6c229137e085c5ed89f10352286c28d8d49143106a66468bda834b19f4017929e810728a40418bdb004e26fc0d281a91432145450d8d4113b106a60d481a5945203c45ed89d9004e26fc480886d0e4a4bbc39586d90006197450f8a210aba3b0424b81a5134602f41c6848709860f2a0d2ca29034a1d8411d833113e106964ec8e1f144a000c5ed81bb1432072c11489bf0376387c51281c71442080c0d283111d321c9450f855d1d82125c2e08a19093a06b450e84c3090e3c6c1db41c797b606b432e41bb845226fc4ec8bdb1a82079a0d2ce23034a2f6c50c86a5143608a40018901137e27646e78313024205143a4814d1f4506b650c81a98a362f6a0d2c9d9034a0cdc42083671405069611489bf1202049c10182d705da1c943988bdb042e335445f8a1a81e31a3c5124049840a157c16c824126722c94545872b0e4a012410586f525de1eac13085cf0ba21f2c07881a5086e0a5c22d81c7258106261588a148273193433e868306220cdc5a1811f0942130c366817b1b4614d40da837d089104be5b7851b0da903e665880c39c4e0fac70c40bba21e3d62031c3250cf501669c6920b04f500f697d83688007192c2e98b6300c6000c30385d3007a07dc246848702720ed40178fe0807b121c0fb8003191a12348e791cb029a00f40fb8003239e121c325863b0c86123431a891f00b215949618563191a1b4c2b3866d025e018c2e980790176000406180f91cee397c26a81a90b2606220d4cc2f184e106c5fb41899972399207cc56f0c120fc440440c39ce206247e940bb825e000c6468563091a1b4c05d830702ca1b7205dc56f090e123409780030cda07dc8e785652586192c31d86430c6a247c02c80790c1202ec0b283f1101214fa05dc5d3090e123409780030ace158c0fb91cf0aca4b0c03c80bb0b26163c061815119723a9a061ce9724da3a0205dc003191a123431a8677008a07dc8e784870c9618ec321891f00b2159496185630372) (q (ReplayFast.packedGroup 6 0x1b9433a80a314aa298c2b0834c814700f403680010a02020c33a804705ae15741a68a590ae616c4051409f85ae242c48689031212243c2ae841b03f62452012c017007a01b40008501010600145b8838d0cea1b9424681a90d1e094a00bc03d235200141918017025e128430f8b70802f00f403680010a02020c33a86e503d9000601e8005235201b42668323014e000408f92ff1ed6005c05a809f092e18f477281a9086202f40e08dd3004902f64dc824f20c5027e8d48005000200f404f86e50de619d40538017016a01b426692ff023e0aec18e81a903da17f40a2907d0c1603ba04fd1a9000234842f4803d014e005c0028323032e128a00bc68b0c7a17a439b8d20800300f403684cd017a00f404f806d099a050404f803d23520c8c4dc812100de3f540ce8001002e132a053c09f007a46a403684cd0646029c05e814313720484170865d0dca279404182db11dd050e03684cd007a027c05380bd028305147d6902b00de069c0ce8170817b437c26240a7813e00f400291a900da1334191811f25fe06047b5872f028202f40a29037014e020c32e8142814f060439784cd25fe051481b8f6b028219d40ad80a71395056e26692ff028a060433a8235207e3dac08f80ef0b261644839868520f902f68d4806d007a027c26692ff064600140c08f6b0e5e050408f8311137226744f1810705de1cac36c815b0cea279405e84eb071a06a43d384910f19056e8d483231372047c002831100da00f404f84cd25fe06047b5872f0282041c177872b0db2278c0418b7f0cba27920a0c11f099a1974372885d01060f7c57e814113b6267442689e4828313340a28261263e3d3205ad1a9064600147b5803d0942050204fc06d2352001447d8145099a027c97f8d2f007a0c8c0ad89090f2604bc2508b710a6a02d4379903711921c0c23640b58dca0eac05a415b813e047c8d48005064623e447d806d093a009429c8914813f07bc01ed1a90646001403684cd02c2063c01e89b902b623e201ed1a9064601b4266800502c2063c09d81f71a0a0c4401e87031a8223ec66d87790e0a0bbc6de8106807b46a4191806d099a00140b0818f0622352447e806d23520c8c266800502c2063c70587790e0a07dc09d831110d60bbc4ed8203007a0574000809f133a0c740d481c18d1e27b201ec06d099a053401e8bdc831f07dc09d8a391f5a059e990855882c301b428084ff0106291c09cc68f014712340d44005a35201b42668323000a140427f8083014628e42408559091a471c00c8537035228fc0b08d730b86235c09c84cf02ce10545dd841082cf28ac888870d1482149c51d416180da133400c818e82bb067403740a38566170c03680050a02020c33a80a3091a06a43478a70827340a40b98e8c8147028c03684cd0032001428080830dca12340d481170b62207208bce9502e640ba051c06d000a140404186750dca05140b0815d13c62794246848f044e06a43c685b11d71001603684cd044a001432e80a30dca00645ca808304da20e47f08503023e04e40a289e5078a045a09cce91043641cc1f880ee814719748d4806d0646028c4dc89cb028a0b3409c907b05ce40fc7d685930b2235cc839907d08e61d2a09cc06d099a0062051d1a900da0c4405189f5027227749a687250e6235bc5234139a35201b4002865d059a08942668323023e070409c8e0d02ce0ae494b41398146277416b865d147e01b42668a39008e28ec24e8139003241ea0e0c213214904e62c9858d0c4d03be83d92ff2025028e03691a90622134c72d40478cbe198c4f24005844a46a403684cd06460c4400289c1008e437c97f84c513e635245154047844a00145188139008e06a483d85b10efe19945194047a3520c8c1128139000a0704697804701461b2407741c19462270410e89a5040a40da077c9c1027a4b8451540a3844a46a4002865d1466011c09c8d2f06462704077806d099a00840f38a2b024a3eb413093111b421e9c04140058272089403684cd000a00ec69780a30382079e36481310a0507060518005008e01b42668225007604e40e0840d076641a20e0d1a900da133401d865d0646063c98880550591063e43c806e8147001402391a900da1334112803b0646028c0c78bbb0359063e09c91a900da1334112803b1a5e197407783230d9208742819037023e050c24680828287133413081e7014f1dc453040a3800a011c09c806d099a089401d90691bfa46a4191813d0796028c037404780da1334112803b0cba04e46768031003a00cc46e81e120d20f2c05187a6807705343558142800b01b4266801901de04e40cf91a900da0c441ac902b031e0cdc1b1904b01ee07040029037041e0674748820704de411c053820900731a842bc8732800b0d648d48323044a04e41b1902b209603dc0028257033e482c3b5903f1d22081c14382770481001612b904b033e034c0548f4d041e40dc38b903f050e1d8c15a8039000a011c01d871f044241a498287bb0456086483d420f9e9a412c10187770dc209e20e0c1391a5e0894107418f86d2040c0e0813923520da40d4818f193e0c8c676800d20fa089449e900f238e040c10e903700de09744d785eb136d09764288d13208e06bc12e8f4c831f0da4161818f038306743c681b8831f04e41b482c3031e095c81590610382) (ReplayFast.packedGroup 6 0xf493e40ef807a488a070ca7b031226da06fc0151a42044a06cc54315dd021e2ed80870bed033e0cd8be4819b1a4452f40c98b6a295a05ec50721cd02ee16b8bb0816b147c00040a38a36000204fc3250909013e1e682f70f65005e00b881106d9005e04f8d83016a0db4161824b014647ec8d6804f05fe2eb449c80bb024a005c01484cb1489005e5da801703ed02ee7ee8fef0ae2299c2408028816b42d41b682c3235a013c7fa816912724542051c24b23f6351204fcd830cee23cc31a809f06da0b0c051867b04722d340e38082814719dc31986670002354c28d851f0e0622340ff409f8cee199c6a9905906da42d4161809f235a013c0a88ff4813f19dc3338d53045d026e7688f130b2a3c8a04bc46705a901565c085590136028c423802718ea144c2408055012d026e04d809f023e06e40d980fd0175026e2ac850d016a026a05dd2c70ab2143406480b5017a4ad405d40c998ea02d404b8055258e2efa05ecacf0da247cc018801d159e2ffc6288c75187a33b405a8c0500aa258c637838d02dd01565c085590a42004c23d8c3d00aa06cc59d817b06822f5a02ac0fd19da047c02a81af013e02e4580801903b9025e61e81b9023e027c1b4836702060c4405e80970ede1cc46b78b3a817b06e42ac92c7097a025405dc549092902d663a8559091212040138521108e004c3118081016a06e40da811f02f61b341a08b3a816b39a42278aab1bca2ffc2f640a3983e049460f82e50ab213e405a836706222e049a687db16761c9462892ef01461ebc63a40b59702027e19b809f187a02d442386b50026025c3b787310d422cea05ac337013e30f459d80130071028e0c99124813f156427c8bc90a26307c0138013108e027c19b8b810fb61b347158c50813f0d9c2ac85130251026e1b48103258e193449e8bbf092a0af4231825b000e16f204bcc3d1a02307a04acbbf159d02462ed92a7032d023622881b50372043410f403d807a1a5404a803d0122023204ac003007a1a3434988f08123066c34688de811f04ec3268108811b00f4346889c8117000c0d4406d8dae201c2568530807b00f441d8691101d00f641a80010a3e146c013803d0526024404780970cfa1c0421785e71bbe072a01ec8350002147c013806d1002028c01e80010a3e009c28a84f901161c0c04f809a8117023404587d7012a210a051c0e10e01027e324843b16c6023404581250f0a02643f787790dda2a3a04dc08d01161f9c4568095885a2a3a036c8350002146c28f8027011a022c04a8852807b000428f80270a360234045803d10a601b404ac7e91ec6219a036c0010a3e009c28d8257012900f6000851f004e200400084f90a2a147c013803d04ae146c045808f00260494131806d0ef21c148cf87dd012b0a4c04a809788761ee2036c00109f204943c2851f0a2a192404c8d0100d902560478701266610ba036c8bd118622b42ec8b62807b00f437487290ee601b409384b50c4a004c175406d99b6215a01ec08d0116048c0d5402d90d20254286802d007a01b4095864d246e025c2388231001e05241a940978a1a33b424f84c300da04cc095802d0c9a025c36d8e01032e02ea04bc06d005a065c1288c68812b1b24036c03d005a127c28688170cfa18cc27980c9000e483c9c292c909e20d841a8828b0fc607143f88482807b21a40d7803d1f0e4a6c036403d90d204cc0d7812b02620254016849f0c9a026c01e86690ad6004c04b91a709161d9c1718f0d03ea3304700827f0bb631a204bc09b002600f41b68e3d069e025c5888dee812f02544348131025615ac3348133035e127c326876705c607d4416403d979e026c04b88690e2600b4260809f10d2130404d812b02621c4c04a802d0bb60e840ba803d028d027e0288222813700b4094409790d204cc095802d012e026c16392c9064a1a940d08ad4813721a409580970bae06bc13e86eb1bca072c0034097868a0b145af406d8d1600b40cb83c2805b31e467a802d179e0ea404f8137012e026c051819b074e0e3403688710c9a108491c8181023e02f410182550bae02d205ec5510f3e1c1430e85d70e4e13d445940b58b4617f419480130489028e04d8097005a34ec05140a7a7360a02051c871179e0e9c04d8097005a0ea41cd806d0a1e193443487bd0ab217e42a6809f026e1084015923915ee13a40518be514dd028e0c08f730bfa0da494386b717ca1bda04fc09b012e06da04dc09700da1b245db4097805a143c000914a805b2f3c1d4850f005a03348d688b7191a035c01581490656051a016c02d041a127c60e402d979e0ea41cd809710f6025c5e7839b005a312a04bc0cd01b2025c6ed88b7118d00b66478bcf075221c4016809b013e3b0c15b87b11925027e016809b0b2e323c5e783a70a1e21c45bb84d91ee62164195831d03c617f42d180cf230d026e28781350ff20be2036c50f10e219f44918f73000e0d3c42c88730c66127c26291f701360844942840125b6213a023c015068d00f62fa87e5010100968f780df022d005e26583a300a5001609d819d02ad000603680010a02020c240806d2352000419180050a02020c09c89d2800b46a4036803d000214040418675008e1b940028311002e0b5c012809f024221ac39587250db2028c5308a5714d612742bb40a3807a01b400085010106)))) (q (q (ReplayFast.packedGroup 6 0x1d62027c48100e90026020807507ca006c0058009086a11042268d931bba016c66b40098082002422381731ae10026020801b00ea0f94004801b09b21a0400582810c961924327804f03f23312027c01b09b2192437c4009809e002c0cf80651b26377466b859d26fe0022032c64b0c9a0df46d081b88083006c02f807507fa0284020864b0c9a0194652837d088e11046d081b9019d010631686290552169402040658016324403a80a707fa019401180a501fa381c3d080e9033e095c642855902fa076c64c40a5814a01d41fe8ca1003632240058c9107ca017c325864918ee033c0cf80090d824aac02b8ea0819f32240058c9118ee097c34082810c9619340f086490c9e04fc26c80dd18f5029603a83fd19420dd40538065003632240058c9101420f9402f8435089a31dc05286c12556313c7508cb50b160aa4300407580ea017a053c05f0c9619240538994818732242b88c9c814f100c0508d39014d02fe020805e814f100c02f864b0c5a18a432485a503c5028602f864b0c5a18a432481428023002c0088d891cc23742032cca1195218a4324862f08c6119c23b8ca5195a13b4297823709a230aa02fc05f0d0232c46bd816502b20ab49c28d3280bf002c314864f00be37e41b2883080bf002c324864f27410176324864d09c6148202dc1f30149013e00580f501da3332025c05d193a012c644401b80be006a020c64b0c92078a00dc01b0082013c005864b0c5a18a4324864f03c616ac90593a080af162c0f1404f809e010402b801b0c9a100c654805b1a060f340858d2d02b235d202dc64b0c92193432781e3047a0f5400c81531a59013e00d804f00b631ec0b48c84809f192c326864f04ca05cc0b68cea8083015c1f2801b0016192c326868100ca37fc6588de7008203d405082ad12ae36dc14390570d7249ec0278257070232ca050c05700ca100c71d816d1961019602b83e50036002c3408cb11bce3864713804106e2019415681531a66029c05086b320ad029e005864b0d02193c0f8938d0a520872050c00b1bce03d4713864b0c5a18a4324864d0c9e16ac6db80c11c9202846e5869b020a1c4c892823c814311a435440658016379c07a864b0c9a193c4ab804f027636dc1e68257033e415c08286b30d364b646e580a104d6337202dc64b0c9a193c13240578106016c00d80830016192c340864f08ca01d46588de700ca031c07a807d043a170412b83dd07b6137c2718e431a66073402b85a11b6e029c22c8e331cd21d3413e40a7850e193c3cc80ee80af18b431486810b4e015c0a982ac80eb192c324899480bf017c005864b0c9a1a04327821d0b8225541dd844d014d006e0098df90016085c6e84017948a0e5451a400b8016005c32586490c9e204465889951a6a0afc10e81f91911002e00d800b1f3202fa00dc0170106002c324864d0036389c1f78b1c8037193400b8083001619241fc83f1003500ae03a802b0185031e1fc83f51c3102fe00b808300161924326856d0a4201f670983f71c750176020803f1b19016e07c802b8056227c650402b87d20fc464e401b8a42388200bc01701ae00ac00d800b0c9a193c3f591c9029604f46758c7b02b2338a02bc05b103d005e00b8013027234d46fc40178026005c15f8139017d005e02e805701aa004c03e8139002e0d9c0eb80ce80bb192406a864b0c9e031c0fc82bf00ba03a408681e3028d031e07f80c700bb0afc316862901ce0af402e8140818f03fc15f864901aa002c325862b0c9a1a0432780e902661e546e7876b190e4acc0a581570fb2031a099c64b0c92366c0f1810d87a6003476c40ff81aa193c325821d00fa2e74160847c81ab192432780130016192c06880d501fe05241618135021a02fc0fc8d57191204cc0b2883f19dd0436327864b021a056a083c86b020d056e324864f0026091a0a4c0ff01a2004c00586490c9e0cb46b18b2302ca033c41f879a828716ac0f1407d8c9618b43148649193e403c167807d00ba078a005c013001504d6325864f10aa2bdc10e41338c961934327816502b2338c1328d14819f050c68f40bf8c961924327821d017d031e63d815919d5002e06781350c5a04cc00580c72119002e099800b05860af445b814901ca2b720a4c00b05860af445b86490c9e0ca464a83671ac623440ac8d1e826704cc32586490c9e265422b40cf801604cc32586490c9e087406781f9048d033e32580ce8267192432783290c96193c15f821d0c9204ca005c16102b60afc340864f0c921e9409a862d053a2d2c005908d0291058632786490f4a0c9c6f6815d9c7a2c420adc0570c9e192419387a50c9608746c4886f020e480c06d833d1bd9015e472805682af192c324864d0c9e08f467141498c92192c32789951cf50506324829d053e2c442d18e08826b04d4325864903c6050409a814680fb192c324864f00f9051e32485fd0b4639220a1c9bd1929050609a8d350bfa3924635864b028217bc2f185fb18c1050632488e68273193c3248328826b0afc324864f0026192c10e832902673624098c10d03f104be08d83b317762ed201ac21d006904ae14f87a8824f122c93181a481370b7404d40b7957a1f5400f80b7014d045e3478bae822719744798665041647c2086c68d01b5012634181b3251601aa01ec03d0091042601e8b508207) (q (ReplayFast.packedGroup 6 0x204c03782a719e206dc2d482a118fa015c0d4405d801e0da4014831f00ab155c0124029801a003c05a802b00a20da418f83e50ab21024201847b0de200a414182a7054621240f1805500c201740394061a1ae3ae4866892f21b223ac23080f50211017607b805d1e423c4c04d8ee11e46070c08c405d82b241d483f80c1208101568558ee702b24132014c00d016a003c1b68ced06d211ec194802b00a21bc420492c7063e0c44008881326462cb4036853305ee00a453380550ce2015c53a898b226d015e039860d045100ae1b480b5073206f424187f10256108c2ac92c70a2615d4301400f801a02d415e82c5001e18cc31d884f0056100c405402b99da1564330854f0d45003e15e82c319da00fc13a81b5001e025c2ac400f801a0af401f8275036a003c015850906cd00ae01f8275001a146427c82bd036a003c004817b04e6004405a8311005200ac5228a750f0628d2007cced0322204a006c011172a004c0068057001e09d409387b8801f015c051801107662e540338369001a02a40288873001d015e5ca802700260034194836d091609d401f400d972a009c008841504862efc006802d0296028c4ca8129045d003600883cb19da00440138243177e105402b80010a2a052c0dc8d730f862e5404183b3027a007c02e8d0f001a0a841b4400d801a16a40e3807280af0044013801300ba00a41d98243036a2e544ca83af0e2601ca00bc38d0122005c533402b98c600ac02b895a805700ac631401185960042015c68f18be014454682c524b200ac05680a90dee1b5c2f3848d0101015e2eb805680bf147c041851500be0e3c5fd8d411631017e02f82d713d9017e02f851b148d017e009851f010602f44e940499d7e096476b4005800a012202ec005047d016e002806080af00145b14051800a3732027c0051089003e002800e80870014021404b800a465a020c005110100fe0028682803700140468682802300142ee8bb5232e02cc54a8b6301624a2c1108cba801701dc856400980220024000851b1476002c009801b01060e3c01f800b004e271a01fc00b010602f416b89e0803728bc00480010a3600fc004801b00160104000851b004e0a4c028875f009e012a028c0010a36009c38185dd016604bc0178e16809f00141b18509037e47fa025c00506d2327c8078acf047602bc38886828083000428d8027052636f414881bf0ebe0d8c807823a807f0014005802700260024001801b23222e542458347007e4dc411d9263005608fc1f1403f8006002c04180c914a9002e004851f0002297c246800a806f16e4041400980122972015c2c5054a4b6a011c3930105006e0158083006e006c0118062805700ac01bc0230e8100ae484802b0036008c04f402b806e00ac0098a3b14aa141c08a89f6806f008c0018ba48057006c6468ad90a02008c560892903be2adc0a280370a36356c01580030cba2b7c57085b520f500de0098acd039e05e466d402b80362b8c00d8c8d15b22adc0a2850107ca1dfc19f86650b722b82011c00914ba006c4e392690002145428d80b5010613e40118b1f12fa302c61482d70026000c53f83931849008e0118d4113c1008e000851b1475006e011801b0a3e00045d2848d0035008e004801b14be1a3c2468c508037009c008d1db14bd002e0668ba080131a3452f40058012193c32680050056008c00d80110012002c32586490d02101430d8ed903c6389c699881b055900ae00880090016192c32486810c9e186c080829704ce22641b4402383b2002200dc01100161a0430d80110016006c01580231c7d00ae20780088037006c00880090c96192432686810c9e00ac2fa852109c63b640288e490e8e0ab40dc81e48057192c32489951c75006e008800b0d02186c00d80111c7e002c011cde11c7618340d4401b8aae002449c8009020218a43178d2d09e238e400d84050b6d006e71d80111c7e388476c84d50b1e292a008c13900260044004864b0c5a18a4324801b080a37e40a18009003637e4011840b1be2103c6fa93130552362440985711916192c324864d0c2d006e32480110c9626546fc40118c961924326848d090e020c6fc83b31be234d40bb40098056006c0088009090e020c325864d0766031c03e402b80361934325802b15e20022015c01b00220024015864d0c96121c1e5402b9ad200ac02e81591a4900ae01580828037123400440118c92193c00983291929002600d805f014e01d40048411002232a406180368023029c02f80750012104400d800b002237846c28dd50ae200de32586490c9a078c5338a3d07aa13f2008c05f00ea002400d804b07ca192c324864d01ea01ec3589249006e00fc0f1858b090200445338a45146a0e546c68e611b550046324864f0cde00a41938010807f00dc03a83e50036002402580f500be01ec35c86c5014e1044325864d017e162c97a83d5035218346ce8e1b0ae230342e340378036029c6cb805f0012384c2b8864b0c9200da004c0a70012061c7168075014e0024654800b1bc2006c6cb803f07fa388402f86ff0b1602fa004c07507fa002c0208009009e016c0798d5e809f006c02f807507fa192c326804f03c200240208065007e015c0b98d6c80cb0ff4326864f1b1e25d402bc64b0c92015c37f405b8036017c005864b0c9237646c2803f00ae) (ReplayFast.packedGroup 6 0x4002801d09f2273468d879d0df612e48f0405980ae0124002801d15b62b4c24c802322de273202bc0290a2a000202ac5cd0351014e024801d1386008c00789c91b7a2702026c8bf005100be05789c8800f00a4000851f005219fc08e817f068e005c00680070a7a02dc29d87a12535005e024813b0092005c1af4007805218ec33f811d0c6619dc0038581077e00bc0068b95043a0224232841324ce498c952400780520efc050800100a6205404485ed0826149439a800723ca4a2c931800d00d64a92024c0a30051011e0098b950915009e013834e808723cc014400b801600fe00e80aa8017002c00ec0f10051002e1a78029117e002c0aa807102d64932005d2ff0016147c00a829a801700740af8163001500761449142802b2f8401485f5004e0d3c0228015172a3484902808501be20440108667003a034c068819505fa191402d8043007e332c7bf88f6807f0c3c2198a830246066201ed1a9005100e6051809e806f1bbc014c42700520ca401480611c8206a40348003026201a4908836d00260abc03282ab00a900a601481a8806b13fc40c8706801302a400440298d5e3902010c0210fbe00dc014921100ba015401f806105ae0932010c7df006e00e4010899500b23902016d13f01064502010c03f006a00dc01c87df004200b443480470b8607f2010c03f0fbe00dc01040358fbe00e4094803d007e004c01b87df00d200d201fc7df007200fa023c0370072155201fc0271c8100f63ef8e40806f21a45e78037007215fc03a80471bc900de01b803d007200fc260865b254100fe84980378fbe2edc01c8027007e1f7c24f8013179e1d14286813705a204a4087848b022200dc040403f80721f7c286803f02521a6201fc7df007200f4286834f06560574690815e806f00dc05f403d979e0eac1d8803f00920be40858713061a04dc068803c809300e43ef8128807f2f3c1d583b111aa042c1d08aad061a18e431f849f01a203940eb81d1011e00f60168d12807312343ef80c48043004c1948034803f3fd400f8fef243e3fc405e80531cd5007e05b87c91fe10016002801f016a00f42468e14800b007c246801f016a0014091818a803f009c002803d03ed005e01381f6800b047c0dc8ced001a06cc00b80fd012e007c33f9333243a47d4003801d0172226c240829d004e17d40028284803f047c00b8039009a00340d98097037203f401e803f00fa113c0ce80b9003e00740108049016a0c8c0a584950f86343c03c84690b5200dc51f81251395012601c811f0372003401f844f153a005c0ce804d0f4206cc01e8c4d00f20124014822d00ae0494030404d801a06cc04b85590a261454013832905bd0126024804d02a23abc2b88ea4809b39fc2b88e8a8093047c0b28153040215c480e4039823e155c0dc81b303aa003401c8481009a2d8400e80ad014e052c03740398d3200040944017823e06cc0bd800d0006005c01c836d062212342ab80270002021a01cc1b30582032a00bc11f036600340dc928900fe007400b80412482001a00bc48d004e047c0dc800d25120074243804d0f422a7403f8003036600f41b6836906220cdc0e9898d015a1c4c00b80a5079614ac01c820102ca012201ec11f00c601a401e81b903661e84264863d256a01040e98368807b00f4031c11f014601dc033807b00da018a03ec36d007e03ec13a818480f721a40dc85f5036631344194077814604a4033c11f12ee026c033806d823e21a401389770a32059c0d640678146018e031807c807b1abc03381210079019e0518060807b1abc0518e4b014601a403b807b000600a402a8013007a019a031c68f00da04840314095815e06a2047c28d011d01d603a88a5011501d6062848d1c82000c013838d00c201a409880290026015403a8a8a8117022c1d3848d03c6028c04a881d030502560d486970b62028c08b408b8116028c04a88ab006f00dc0d44095800622ac0158094811702042d98037011502fe00991fb1de602fc14c9150817f004c8fd8ef3216a13040d1408387d6020a05ec3f1010502de1f480828167141c04140b18a02020a057c5bf010502b629191f2801314c400440a98a960022053c547001102962538008814319f4004409b801a34f204bc1d30b31025642f8a6881230e440414039933a266c4d48039133d01d616c82d700e9023681a8ebf02b2426a034c5d7001a0b1496d8487092602da02cc3450d920154246818d005e002416283590bae182412b925910e601642fa92a9090610642f3828700d210749728295020500a60148a66806b00a401a4087805207a2040c02914dd01f601481c880f700a43f940778052249203ac02915fd01b60148aec80cf00a44a74065805227fa031c0291331018601489d080bb00a44f540578052291202ac02914e900ae2da8082805317ec4c380030855005e297800880231754676836706da2d1414e889a801f0e3c041400d801a000c0cb82911c1a003c04a85f5002209c40df40118f9e0032007c00d1c1a0a440cb80030bb602d40078db5066a0924043400f801a33b40dd8197042a4acc0ce827100550036158800d0052003c1b4831f0aae0362006c0570052003400780b506d20c7c00880551a6a06dc00b4057801e0da401481db001a02d40158051119600fc1b6831f19da01740f18557091e))) (q (ReplayFast.packedGroup 5 0x38c97d92ff003a004401782330c0a027400980930072493200ec001008a00f200dc3df07c200cc072814a800300f449c8000803300b4774400180320002007c01d0046003c00d400180020b4a014c001022600a2022c12d005101060f78028807700045cd40398002203201ac51f005100be3328028803f0004505401d8002281200dc00117210066000834e802f0004192400d80022832005c691000900260d4868f0009001e28d8028800b006c0028017000e291c0108a5301620032003c0050052001c4e98017001202cc333800c800b00040028a69002e001c51b800b003602440228027004202ac52383b30166456200bc0290a2a294c28d8a470932147c27c8007146e29dc0028a69226200ac5388665036200244e940058002001450a400780022854002801713a6001c53440178002285400c802900020074523800b0166005402280270a2a02ac2f487d1002e175469f80e12265005e014800b008a145400b401d801600842408044802f00a400a80b30bd21ee2003c007148e04940098a010036008c25b80a1002d006e0008a15003312340f540178052012c646800114020b641728013142a234c17487250e62294c36389ec801b0004529801302ce27b41929212800f0b94003400980520b9402f877e800f00e40144005800607aa000c0290002005c0d480090092323402c8a2b13b635045164001805200240068005024a10d400b81a90006000418884f9003a012464680b507660f2c04c87790e0a01a410e800700762e54083808c800f003400e80490276005c0d480030622002410e81071fbd00160248a410052012400b81a9000628f44ee8435000e002400280b5079602ec02889a6802f01243e280290002001c004801d0d1e001405a805f0096006406d821d002e02bc534401980520004003801d0d1e00246de805e802f00a405a8c8d1fca4bfc69085ba801b00a405a802911e600a433b8667001a00740248005002604ec00f40118cee00a2006c00d00b600441b680171279004601480b50021005e009805b06da20442458040801300a405a8049002e00241d9800300a9002600e8049003204ec02b8005138a270c4e9801b137200d40a28fa7189a053c86f80088037005c00e80492239006602b800d003a004c4e689c5133626e44e980eb1375005e0148057003a000400b805b00ba2e5400380191b7a006c017805300e50046014804700221ee202ec007005246440d440598052175400387b8802f005c00e805900ab007402a40598006272200bc05b00b200740ec8017009d016e05a802880b300a405a80950092007402c805b0046478202dc0290092) (q (ReplayFast.packedGroup 2 0x3c1a58003009e001c002801f001a00ac8ad400f807e0002002c005001d001e1d98005800e001426191fb0042010497f80750049001631b80368003005c01e8035009a0044000814d00864bec01e80450026006c002803b0086000c8a380190116046a00dc4e3003500460268001029a00cc018814f01ca) (ReplayFast.packedGroup 0 0x24246800b0012000401380150052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38893 : (runProg 6 (evenMask 217) (s38893,get4 s38893 0) p38893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h93 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38893 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4127 u20 20) u84 84),Z7144,(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z5741,Z1848,Z1848⟩,⟨(R Z2874 u117 117),Z6580,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4406 u93 93) u117 117),(R Z7293 u80 80),(R Z190 u84 84)⟩,⟨(R Z1128 u94 94),Z5206,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5964,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u126 Z3204 126),Z6751,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4909 u20 20) u84 84),Z7588,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1346,(R (R (R Z5430 u91 91) u93 93) u127 127),Z1346,Z1346⟩,⟨(R u12 Z2251 12),Z6148,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3501,Z6855,Z3501,Z3501⟩⟩,⟨⟨Z609,Z5031,(R Z7830 u116 116),Z609⟩,⟨(R u65 Z1695 65),(R Z5584 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z6352,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3722,Z6976,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4160 u20 20) u84 84),(R Z7191 u80 80),(R u65 Z23 65)⟩,⟨(R Z914 u84 84),(R (R Z5133 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1893,(R Z5787 u127 127),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6638,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,Z4474,(R (R Z7409 u80 80) u116 116),Z268⟩,⟨(R u71 Z1167 71),(R Z5257 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z6002,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z6775,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z452 12),(R Z4933 u117 117),(R Z7641 u116 116),(R u12 Z452 12)⟩,⟨(R u12 Z1413 12),(R Z5479 u91 91),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2292 u76 76),Z6196,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3548,(R Z6881 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z653,(R (R Z5060 u20 20) u84 84),Z653,Z653⟩,⟨Z1746,Z5629,Z1746,Z1746⟩,⟨Z2658,Z6404,Z2658,Z2658⟩,⟨Z3799,Z7042,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4211,(R Z7225 u116 116),(R u1 Z39 1)⟩,⟨Z1032,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1032,Z1032⟩,⟨(R u104 Z1951 104),Z5825,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),Z6700,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4598,(R Z7464 u80 80),(R u7 Z305 7)⟩,⟨Z1217,Z5344,Z1217,Z1217⟩,⟨Z2177,Z6040,Z2177,Z2177⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4965 u91 91) u127 127),Z7734,(R Z492 u76 76)⟩,⟨Z1566,(R Z5509 u93 93),Z1566,Z1566⟩,⟨(R Z2425 u48 48),Z6248,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3595,(R Z6899 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5077 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1770,Z5661,Z1770,Z1770⟩,⟨Z2680,Z6464,Z2680,Z2680⟩,⟨Z3859,Z7064,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z87,(R Z4318 u91 91),Z7261,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5178 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5861 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6732,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4702,Z7508,(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z5392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6100,Z2222,Z2222⟩,⟨Z3443,(R Z6827 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),Z4993,(R Z7780 u116 116),(R u12 Z555 12)⟩,⟨(R u64 Z1626 64),(R Z5537 u93 93),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u57 Z2518 57),(R Z6308 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,(R Z6932 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1816,(R Z5698 u117 117),Z1816,Z1816⟩,⟨Z2825,Z6518,Z2825,Z2825⟩,⟨(R Z4068 u93 93),Z7089,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4132 u20 20) u84 84) u91 91),Z7154,(R u1 Z11 1)⟩,⟨(R Z885 u20 20),(R (R Z5119 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1855 104),(R Z5752 u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2878,Z6598,Z2878,Z2878⟩⟩,⟨⟨Z194,Z4422,(R Z7299 u80 80),Z194⟩,⟨(R u7 Z1137 7),(R Z5222 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5974,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u64 Z3221 64),Z6755,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4913 u20 20) u84 84),Z7593,(R u1 Z398 1)⟩,⟨Z1358,(R Z5435 u91 91),Z1358,Z1358⟩,⟨(R u12 Z2258 12),(R Z6162 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3519,(R Z6861 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z5047 u117 117),Z621,Z621⟩,⟨(R u65 Z1704 65),Z5589,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6362,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3739,Z6988,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4171 u20 20) u84 84),(R Z7195 u80 80),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,Z5793,Z1902,Z1902⟩,⟨(R u121 Z2949 121),(R Z6648 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z287,Z4514,(R Z7440 u80 80),Z287⟩,⟨(R u71 Z1174 71),Z5287,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z6014,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R Z6782 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z472,Z4944,Z7659,Z472⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5487 u91 91) u127 127),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6208,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3566,(R Z6886 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5064 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1753,(R Z5642 u127 127),Z1753,Z1753⟩,⟨(R Z2662 u116 116),Z6416,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3808,Z7046,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4243,Z7241,(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5159 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1960,Z5829,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6710 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4614,(R Z7468 u80 80),(R u7 Z316 7)⟩,⟨Z1228,Z5371,Z1228,Z1228⟩,⟨(R Z2187 u110 110),Z6052,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3382,Z6808,Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4971 u93 93),(R Z7746 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨Z1578,(R Z5513 u93 93),Z1578,Z1578⟩,⟨(R u112 Z2429 112),Z6264,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3611,Z6905,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5082 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨(R Z2692 u20 20),Z6484,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3866,(R Z7070 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4332 u91 91),Z7268,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1106,Z1106⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5866,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3058 121),Z6737,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4715 u117 117),Z7518,(R u71 Z333 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5415,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2232,Z6108,Z2232,Z2232⟩,⟨Z3454,Z6839,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z559 12),(R Z5001 u127 127),(R Z7792 u116 116),(R u12 Z559 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5550 u93 93) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6318 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3671,(R Z6938 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R Z5702 u117 117),Z1821,Z1821⟩,⟨Z2829,(R Z6528 u116 116),Z2829,Z2829⟩,⟨Z4083,Z7103,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4140 u20 20) u84 84),(R Z7161 u116 116),(R u1 Z15 1)⟩,⟨Z899,(R (R Z5124 u20 20) u84 84),Z899,Z899⟩,⟨(R Z1868 u116 116),Z5759,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u64 Z2896 64),Z6608,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4450,Z7322,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2075 104),Z5986,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6760,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4918 u20 20) u84 84),Z7602,(R u65 Z422 65)⟩,⟨Z1394,(R Z5441 u91 91),Z1394,Z1394⟩,⟨Z2271,(R Z6174 u80 80),Z2271,Z2271⟩,⟨Z3527,Z6866,Z3527,Z3527⟩⟩,⟨⟨Z629,(R Z5052 u117 117),Z629,Z629⟩,⟨Z1724,Z5602,Z1724,Z1724⟩,⟨Z2620,Z6376,Z2620,Z2620⟩,⟨Z3757,Z7001,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4179 u20 20) u84 84),Z7203,(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5142 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1922 u117 117),Z5808,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,(R Z4539 u117 117),(R Z7449 u80 80),Z292⟩,⟨Z1197,(R Z5311 u127 127),Z1197,Z1197⟩,⟨Z2136,(R Z6022 u116 116),Z2136,Z2136⟩,⟨Z3351,(R Z6786 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z484,Z4950,(R Z7676 u116 116),Z484⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5500 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2344 u110 110),Z6224,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3572,Z6890,Z3572,Z3572⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1758,(R Z5647 u117 117),Z1758,Z1758⟩,⟨Z2667,Z6428,Z2667,Z2667⟩,⟨Z3824,(R Z7051 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4266,Z7249,(R u65 Z64 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5163 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1969,Z5835,Z1969,Z1969⟩,⟨Z3018,(R Z6716 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R Z4633 u117 117),(R (R Z7477 u80 80) u116 116),(R u71 Z320 71)⟩,⟨Z1232,Z5377,Z1232,Z1232⟩,⟨Z2194,Z6062,Z2194,Z2194⟩,⟨Z3388,(R Z6816 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4978 u93 93) u127 127),(R Z7764 u116 116),(R u12 Z547 12)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5518 u93 93),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2438,Z6284,Z2438,Z2438⟩,⟨Z3641,Z6920,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5086 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1793,(R Z5679 u127 127),Z1793,Z1793⟩,⟨(R (R Z2744 u54 54) u61 61),Z6494,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3927,(R Z7074 u80 80),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4369 u93 93),Z7272,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R Z5870 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3095 u58 58),Z6741,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4727 u127 127),Z7535,(R u7 Z337 7)⟩,⟨Z1316,(R (R Z5419 u91 91) u93 93),Z1316,Z1316⟩,⟨Z2238,Z6116,Z2238,Z2238⟩,⟨Z3470,Z6845,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z563 12),Z5013,(R Z7801 u116 116),(R u12 Z563 12)⟩,⟨(R u1 Z1663 1),(R (R Z5565 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6326 u80 80),Z2576,Z2576⟩,⟨Z3708,(R (R Z6944 u80 80) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z5706 u127 127),Z1828,Z1828⟩,⟨Z2837,Z6538,Z2837,Z2837⟩,⟨(R Z4105 u117 117),Z7130,(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4150 u20 20) u84 84),Z7179,(R u65 Z19 65)⟩,⟨Z910,(R (R Z5128 u20 20) u84 84),Z910,Z910⟩,⟨Z1876,(R Z5779 u117 117),Z1876,Z1876⟩,⟨(R u104 Z2920 104),(R Z6622 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4465 u127 127),(R Z7386 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5248,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5994,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,(R Z6764 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4923 u93 93),(R Z7621 u116 116),(R u65 Z430 65)⟩,⟨(R u12 Z1404 12),(R (R Z5463 u91 91) u127 127),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u112 Z2279 112),Z6184,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3534,(R Z6872 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z649 u93 93),(R Z5056 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1735,Z5614,Z1735,Z1735⟩,⟨Z2652,Z6392,Z2652,Z2652⟩,⟨Z3778,Z7037,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7213 u116 116),Z35⟩,⟨(R Z969 u91 91),(R (R Z5148 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5812 u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6690,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,Z4566,(R Z7453 u80 80),Z296⟩,⟨Z1206,(R Z5324 u91 91),Z1206,Z1206⟩,⟨(R (R Z2162 u46 46) u58 58),Z6030,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3357,(R (R Z6791 u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),(R Z4958 u91 91),Z7708,(R Z488 u76 76)⟩,⟨Z1554,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1554,Z1554⟩,⟨Z2413,(R Z6234 u80 80),Z2413,Z2413⟩,⟨Z3589,Z6894,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z5073 u20 20) u84 84) u91 91),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1762,(R Z5651 u127 127),Z1762,Z1762⟩,⟨Z2672,(R Z6444 u116 116),Z2672,Z2672⟩,⟨Z3837,Z7058,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4280,(R Z7255 u116 116),(R u65 Z68 65)⟩,⟨Z1077,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5854,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z6724,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4674,(R (R Z7488 u80 80) u116 116),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z5382,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6080,Z2212,Z2212⟩,⟨Z3427,Z6822,Z3427,Z3427⟩⟩,⟨⟨(R u12 Z551 12),Z4989,Z7772,(R u12 Z551 12)⟩,⟨Z1606,(R Z5527 u93 93),Z1606,Z1606⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z6296 u80 80),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3647,Z6925,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1808,(R Z5694 u117 117),Z1808,Z1808⟩,⟨(R u126 Z2815 126),Z6506,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4056,Z7083,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4388 u93 93),Z7279,(R u12 Z159 12)⟩,⟨(R Z1123 u94 94),(R (R Z5190 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5956,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R Z3120 u128 128),(R Z6746 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4905 u20 20) u84 84),(R Z7562 u116 116),(R u71 Z361 71)⟩,⟨(R Z1336 u94 94),(R (R Z5425 u91 91) u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨Z3488,Z6849,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z569 12),Z5019,(R Z7817 u116 116),(R u12 Z569 12)⟩,⟨(R u1 Z1675 1),(R Z5578 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6340 u80 80),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3715,Z6955,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,Z5723,Z1838,Z1838⟩,⟨Z2857,(R Z6562 u116 116),Z2857,Z2857⟩,⟨(R (R Z4122 u20 20) u84 84),Z7138,(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4128 u20 20) u84 84),Z7146,(R u1 Z5 1)⟩,⟨Z864,(R (R Z5115 u20 20) u84 84),Z864,Z864⟩,⟨(R u104 Z1849 104),(R (R Z5749 u117 117) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6588,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4408 u93 93) u117 117),(R Z7295 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5208 u91 91) u93 93),Z1129,Z1129⟩,⟨(R u104 Z2068 104),Z5968,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6752,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4910 u20 20) u84 84),Z7589,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1347,(R Z5431 u91 91),Z1347,Z1347⟩,⟨(R u12 Z2252 12),Z6154,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3503,Z6856,Z3503,Z3503⟩⟩,⟨⟨Z615,(R Z5032 u117 117),Z7831,Z615⟩,⟨(R u65 Z1698 65),(R (R Z5585 u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z6356,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3733,Z6978,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4166 u20 20) u84 84),(R Z7192 u80 80),(R u65 Z24 65)⟩,⟨Z915,(R (R (R Z5134 u20 20) u84 84) u117 117),Z915,Z915⟩,⟨Z1894,(R Z5788 u127 127),Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6640,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,Z4478,(R Z7413 u80 80),Z269⟩,⟨(R u71 Z1169 71),Z5274,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6004,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z6776,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z453 12),Z4934,Z7652,(R u12 Z453 12)⟩,⟨Z1433,(R (R Z5480 u91 91) u127 127),Z1433,Z1433⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨Z3550,(R Z6883 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z654,(R (R Z5061 u20 20) u84 84),Z654,Z654⟩,⟨Z1749,Z5630,Z1749,Z1749⟩,⟨Z2659,Z6408,Z2659,Z2659⟩,⟨Z3800,Z7043,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4219,Z7227,(R u1 Z40 1)⟩,⟨Z1034,(R (R Z5154 u20 20) u84 84),Z1034,Z1034⟩,⟨(R u104 Z1953 104),Z5826,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2962 121),(R Z6702 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4599,(R Z7465 u80 80),(R u7 Z306 7)⟩,⟨Z1222,Z5350,Z1222,Z1222⟩,⟨(R Z2183 u110 110),(R Z6044 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3376,Z6802,Z3376,Z3376⟩⟩,⟨⟨Z493,(R Z4966 u93 93),Z7737,Z493⟩,⟨Z1568,(R Z5510 u93 93),Z1568,Z1568⟩,⟨(R Z2426 u48 48),Z6252,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3606,Z6900,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5078 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z5662 u127 127),Z1771,Z1771⟩,⟨Z2683,Z6468,Z2683,Z2683⟩,⟨Z3861,Z7065,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R Z4319 u91 91),Z7262,Z88⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5862 u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3034 57),(R Z6733 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4706 u127 127),(R Z7510 u116 116),(R u71 Z330 71)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5394,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2224,Z6102,Z2224,Z2224⟩,⟨Z3445,Z6832,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z556 12),Z4994,Z7781,(R u12 Z556 12)⟩,⟨Z1637,(R (R Z5538 u93 93) u117 117),Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z6310 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z6934 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1817,Z5699,Z1817,Z1817⟩,⟨Z2826,Z6520,Z2826,Z2826⟩,⟨Z4069,Z7091,Z4069,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4134 u20 20) u84 84) u93 93),Z7155,(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R (R Z5121 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1857 104),Z5753,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u64 Z2883 64),Z6600,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4428,(R Z7300 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5223 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2072 104),Z5976,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3231,Z6756,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4915 u20 20) u84 84),Z7594,(R u65 Z415 65)⟩,⟨Z1361,(R Z5437 u91 91),Z1361,Z1361⟩,⟨(R u12 Z2262 12),(R Z6164 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3521,Z6862,Z3521,Z3521⟩⟩,⟨⟨Z623,Z5048,Z623,Z623⟩,⟨Z1706,Z5590,Z1706,Z1706⟩,⟨Z2613,Z6368,Z2613,Z2613⟩,⟨Z3750,(R Z6990 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7198 u80 80),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5138 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z5794,Z1919,Z1919⟩,⟨(R u121 Z2950 121),Z6652,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z288,Z4518,(R (R Z7442 u80 80) u116 116),Z288⟩,⟨(R u71 Z1175 71),(R Z5288 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z6016,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3331,(R Z6783 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z473,Z4946,Z7663,Z473⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5495 u91 91) u117 117),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2334,Z6212,Z2334,Z2334⟩,⟨Z3568,Z6887,Z3568,Z3568⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5065 u20 20) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,(R Z5643 u117 117),Z1755,Z1755⟩,⟨(R Z2663 u116 116),Z6418,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3809,Z7047,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4252 u127 127),Z7244,(R u1 Z45 1)⟩,⟨Z1047,(R (R Z5160 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u104 Z1962 104),(R Z5831 u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6712 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4620 u127 127),(R Z7470 u80 80),(R u7 Z317 7)⟩,⟨(R Z1229 u84 84),(R Z5372 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2188 u110 110),Z6056,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3384,Z6810,Z3384,Z3384⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4975 u93 93) u117 117),Z7747,(R Z541 u76 76)⟩,⟨Z1579,(R Z5515 u93 93),Z1579,Z1579⟩,⟨(R u112 Z2431 112),Z6268,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3613,Z6906,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5083 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,(R Z5671 u127 127),Z1789,Z1789⟩,⟨Z2735,(R Z6486 u116 116),Z2735,Z2735⟩,⟨Z3868,(R Z7071 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4336 u91 91),Z7269,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5867 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6738,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z334,(R (R Z4720 u117 117) u127 127),(R Z7520 u116 116),Z334⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5416 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2233,(R Z6110 u80 80),Z2233,Z2233⟩,⟨Z3455,Z6840,Z3455,Z3455⟩⟩,⟨⟨(R u12 Z560 12),Z5010,Z7793,(R u12 Z560 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5558 u93 93) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6320 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,(R Z6939 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R Z5703 u117 117),Z1822,Z1822⟩,⟨Z2830,Z6532,Z2830,Z2830⟩,⟨Z4084,Z7107,Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4142 u20 20) u84 84),(R Z7168 u116 116),(R u1 Z16 1)⟩,⟨Z907,(R (R Z5125 u20 20) u84 84),Z907,Z907⟩,⟨Z1871,(R Z5760 u127 127),Z1871,Z1871⟩,⟨(R u104 Z2907 104),Z6614,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4456 u117 117),Z7337,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5235,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5988,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6761,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4919 u20 20) u84 84),Z7604,(R u65 Z424 65)⟩,⟨(R u12 Z1397 12),(R (R Z5442 u91 91) u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u112 Z2273 112),(R Z6176 u80 80),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3530,(R Z6867 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z632,(R (R Z5053 u117 117) u127 127),Z632,Z632⟩,⟨Z1726,Z5606,Z1726,Z1726⟩,⟨Z2623,Z6378,Z2623,Z2623⟩,⟨Z3763,Z7005,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4180 u20 20) u84 84),Z7204,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R Z5143 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1923 u117 117),Z5809,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),(R Z6666 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z293,Z4543,(R Z7450 u80 80),Z293⟩,⟨Z1198,(R Z5312 u127 127),Z1198,Z1198⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6024 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3352,(R Z6787 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z485,(R Z4951 u127 127),Z7701,Z485⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5501 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2345 u110 110),(R Z6226 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3574,Z6891,Z3574,Z3574⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5070 u20 20) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1759,(R Z5648 u117 117),Z1759,Z1759⟩,⟨Z2668,Z6436,Z2668,Z2668⟩,⟨Z3825,Z7054,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4275,Z7250,(R u65 Z65 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5164 u20 20) u84 84) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1975 u110 110),(R Z5836 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3019 57),Z6717,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4636 u117 117),(R (R Z7484 u80 80) u116 116),(R u71 Z321 71)⟩,⟨(R Z1233 u84 84),Z5379,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2198,Z6068,Z2198,Z2198⟩,⟨Z3390,Z6817,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z548 12),Z4979,Z7765,(R u12 Z548 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2440,(R Z6288 u116 116),Z2440,Z2440⟩,⟨Z3642,Z6922,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,Z5685,Z1797,Z1797⟩,⟨(R u126 Z2809 126),Z6500,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4052 u20 20) u84 84),(R Z7075 u80 80),(R (R Z4052 u20 20) u84 84),(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4371 u93 93),Z7274,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R (R Z5187 u20 20) u84 84) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R (R Z5871 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,Z6742,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z339 7),(R Z4728 u127 127),Z7538,(R u7 Z339 7)⟩,⟨Z1317,(R (R Z5421 u91 91) u93 93),Z1317,Z1317⟩,⟨Z2239,Z6120,Z2239,Z2239⟩,⟨Z3471,(R Z6846 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u12 Z564 12),Z5015,(R Z7806 u116 116),(R u12 Z564 12)⟩,⟨(R u1 Z1666 1),(R Z5572 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6328 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3710,Z6947,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R Z5707 u127 127),Z1832,Z1832⟩,⟨Z2839,Z6542,Z2839,Z2839⟩,⟨Z4113,Z7133,Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4152 u20 20) u84 84),Z7184,(R u65 Z20 65)⟩,⟨(R Z911 u84 84),(R (R Z5129 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1879,Z5780,Z1879,Z1879⟩,⟨(R (R Z2926 u116 116) u128 128),Z6626,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z247,(R Z4466 u127 127),(R Z7403 u80 80),Z247⟩,⟨(R u71 Z1161 71),Z5253,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5996,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3319,Z6767,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),Z4925,Z7622,(R u65 Z431 65)⟩,⟨(R u12 Z1406 12),(R Z5470 u91 91),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u112 Z2280 112),Z6188,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3545,Z6878,Z3545,Z3545⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5057 u20 20) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨Z2655,(R Z6394 u116 116),Z2655,Z2655⟩,⟨Z3780,(R Z7038 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7217,(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5149 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5813 u117 117) u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R Z6694 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z297,Z4590,(R Z7457 u80 80),Z297⟩,⟨(R Z1207 u20 20),(R (R Z5326 u91 91) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2164,Z6032,Z2164,Z2164⟩,⟨Z3359,Z6794,Z3359,Z3359⟩⟩,⟨⟨(R Z489 u76 76),(R Z4961 u91 91),(R Z7710 u116 116),(R Z489 u76 76)⟩,⟨Z1557,(R Z5506 u91 91),Z1557,Z1557⟩,⟨Z2415,(R Z6236 u80 80),Z2415,Z2415⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R (R Z5074 u20 20) u84 84) u93 93),Z705,Z705⟩,⟨Z1763,(R Z5652 u127 127),Z1763,Z1763⟩,⟨Z2674,Z6448,Z2674,Z2674⟩,⟨Z3840,Z7059,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4284,Z7256,(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5169 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z5855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),Z6725,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4679 u117 117),Z7491,(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z5387,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6092,Z2213,Z2213⟩,⟨Z3428,Z6823,Z3428,Z3428⟩⟩,⟨⟨(R u12 Z552 12),(R Z4990 u127 127),(R Z7774 u116 116),(R u12 Z552 12)⟩,⟨Z1614,(R Z5529 u93 93),Z1614,Z1614⟩,⟨Z2507,(R Z6300 u80 80),Z2507,Z2507⟩,⟨Z3649,Z6926,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1813,Z5695,Z1813,Z1813⟩,⟨(R u126 Z2816 126),Z6508,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4060,Z7084,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4390 u93 93),(R Z7288 u116 116),(R Z164 u20 20)⟩,⟨(R Z1124 u94 94),(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5958,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6748,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4906 u20 20) u84 84) u91 91),Z7568,(R u71 Z363 71)⟩,⟨(R Z1337 u94 94),(R (R Z5426 u91 91) u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2244,Z6132,Z2244,Z2244⟩,⟨Z3489,Z6852,Z3489,Z3489⟩⟩,⟨⟨Z599,(R Z5020 u127 127),(R Z7821 u116 116),Z599⟩,⟨(R u65 Z1689 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2593,(R (R Z6342 u80 80) u116 116),Z2593,Z2593⟩,⟨Z3716,(R Z6957 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u40 40),(R Z5724 u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2858,Z6568,Z2858,Z2858⟩,⟨(R (R Z4123 u20 20) u84 84),Z7141,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7150 u116 116),(R u1 Z6 1)⟩,⟨Z882,(R (R Z5117 u20 20) u84 84),Z882,Z882⟩,⟨(R u104 Z1851 104),Z5750,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2876 u127 127),Z6592,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4418 u93 93) u127 127),(R Z7297 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5209 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2069 104),(R Z5970 u80 80),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u64 Z3219 64),Z6753,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z387,(R (R Z4911 u20 20) u84 84),Z7590,Z387⟩,⟨Z1349,(R Z5433 u91 91),Z1349,Z1349⟩,⟨Z2256,Z6156,Z2256,Z2256⟩,⟨Z3505,Z6859,Z3505,Z3505⟩⟩,⟨⟨Z618,Z5034,(R Z7832 u116 116),Z618⟩,⟨(R u65 Z1700 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),Z6358,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3737,(R Z6980 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4167 u20 20) u84 84),(R Z7193 u80 80),(R u65 Z25 65)⟩,⟨(R Z916 u84 84),(R (R Z5135 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1895,Z5790,Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z6644,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,Z4482,(R Z7419 u80 80),Z270⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z6006,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3324,(R Z6779 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u12 Z456 12),Z4935,Z7654,(R u12 Z456 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5483 u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2310,Z6202,Z2310,Z2310⟩,⟨Z3563,Z6884,Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R Z5062 u20 20) u84 84),Z657,Z657⟩,⟨Z1750,(R Z5631 u127 127),Z1750,Z1750⟩,⟨(R Z2660 u116 116),Z6410,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,Z7044,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4221,Z7232,(R u1 Z41 1)⟩,⟨Z1038,(R (R Z5155 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u104 Z1954 104),(R Z5827 u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2963 121),(R Z6704 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4602,(R (R Z7466 u80 80) u116 116),(R u7 Z314 7)⟩,⟨Z1223,(R Z5351 u127 127),Z1223,Z1223⟩,⟨(R Z2185 u110 110),Z6046,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3378,(R Z6804 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z503 12),(R Z4967 u93 93),Z7738,(R u12 Z503 12)⟩,⟨Z1574,(R Z5511 u93 93),Z1574,Z1574⟩,⟨Z2427,Z6256,Z2427,Z2427⟩,⟨Z3609,(R Z6902 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5079 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,Z5663,Z1773,Z1773⟩,⟨(R Z2689 u20 20),Z6472,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3862,(R Z7066 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4322 u91 91),(R Z7263 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5180 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5863 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z3046 121),Z6735,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4707 u127 127),Z7512,(R u71 Z331 71)⟩,⟨Z1288,Z5395,Z1288,Z1288⟩,⟨Z2225,Z6104,Z2225,Z2225⟩,⟨Z3446,Z6835,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z557 12),Z4996,Z7783,(R u12 Z557 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5541 u93 93) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6312 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z6936 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z811,(R (R (R Z5097 u20 20) u84 84) u91 91),Z811,Z811⟩,⟨Z1818,Z5700,Z1818,Z1818⟩,⟨Z2827,Z6524,Z2827,Z2827⟩,⟨Z4072,(R Z7093 u116 116),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7156 u116 116),(R u1 Z13 1)⟩,⟨Z895,(R (R Z5122 u20 20) u84 84),Z895,Z895⟩,⟨Z1859,Z5755,Z1859,Z1859⟩,⟨Z2885,Z6602,Z2885,Z2885⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4434,(R Z7303 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5227 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5980,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6757,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4916 u20 20) u84 84),Z7596,(R u65 Z418 65)⟩,⟨Z1363,(R Z5438 u91 91),Z1363,Z1363⟩,⟨(R u112 Z2269 112),Z6168,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3522,Z6863,Z3522,Z3522⟩⟩,⟨⟨Z625,(R Z5050 u127 127),Z625,Z625⟩,⟨Z1712,Z5596,Z1712,Z1712⟩,⟨Z2617,Z6370,Z2617,Z2617⟩,⟨Z3754,Z6992,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7199 u80 80),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R (R Z5139 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1920 u117 117),(R Z5803 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),Z6658,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z290,Z4519,(R Z7444 u80 80),Z290⟩,⟨Z1177,Z5290,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6018,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,(R Z6784 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z476,Z4947,(R Z7665 u116 116),Z476⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5498 u91 91) u127 127),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2336,Z6218,Z2336,Z2336⟩,⟨Z3569,Z6888,Z3569,Z3569⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5067 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1756,Z5644,Z1756,Z1756⟩,⟨(R Z2664 u116 116),Z6420,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3821,Z7049,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4256 u91 91),(R Z7246 u116 116),(R u65 Z62 65)⟩,⟨Z1049,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1049,Z1049⟩,⟨(R u104 Z1963 104),(R Z5832 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6713,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4630,(R (R Z7472 u80 80) u116 116),(R u71 Z318 71)⟩,⟨(R Z1230 u84 84),Z5374,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨Z3385,Z6811,Z3385,Z3385⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4976 u93 93),(R Z7752 u116 116),(R (R Z543 u76 76) u91 91)⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5516 u93 93),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R u112 Z2432 112),Z6272,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3620,Z6913,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z5676 u117 117),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6488 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,(R Z7072 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4340 u91 91),(R Z7270 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R (R Z5184 u20 20) u84 84),Z1109,Z1109⟩,⟨(R u71 Z2018 71),(R Z5868 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6739,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),Z4722,(R Z7529 u116 116),(R u7 Z335 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5417 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2236,(R Z6112 u80 80),Z2236,Z2236⟩,⟨Z3458,Z6841,Z3458,Z3458⟩⟩,⟨⟨(R u12 Z561 12),(R Z5011 u127 127),(R Z7796 u116 116),(R u12 Z561 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5561 u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),(R Z6322 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3677,(R Z6940 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1826,(R (R Z5704 u117 117) u127 127),Z1826,Z1826⟩,⟨Z2833,Z6534,Z2833,Z2833⟩,⟨Z4088,Z7128,Z4088,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4147 u20 20) u84 84),(R Z7170 u116 116),(R u1 Z17 1)⟩,⟨Z908,(R (R (R Z5126 u20 20) u84 84) u127 127),Z908,Z908⟩,⟨Z1873,Z5766,Z1873,Z1873⟩,⟨Z2908,Z6616,Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4458,Z7366,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5245,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2079 104),Z5990,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6762 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4920 u20 20) u84 84) u127 127),Z7612,(R u65 Z427 65)⟩,⟨Z1398,(R (R Z5453 u91 91) u127 127),Z1398,Z1398⟩,⟨(R u112 Z2274 112),Z6178,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3531,Z6868,Z3531,Z3531⟩⟩,⟨⟨(R Z646 u93 93),Z5054,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1729,(R Z5607 u127 127),Z1729,Z1729⟩,⟨Z2632,Z6380,Z2632,Z2632⟩,⟨Z3775,Z7018,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4183 u20 20) u84 84),Z7207,(R u65 Z33 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5146 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1924,(R Z5810 u127 127),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6668 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,Z4554,(R (R Z7451 u80 80) u116 116),Z294⟩,⟨(R Z1203 u20 20),(R Z5318 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6026,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3353,(R Z6789 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z486,(R (R Z4952 u91 91) u93 93),Z7704,Z486⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5502 u91 91) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2346 u110 110),(R Z6228 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3575,Z6892,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5071 u20 20) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1760,(R (R Z5649 u117 117) u127 127),Z1760,Z1760⟩,⟨Z2669,Z6440,Z2669,Z2669⟩,⟨Z3830,Z7055,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4276,Z7253,(R u65 Z66 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5166 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,(R Z5837 u127 127),Z1977,Z1977⟩,⟨(R u57 Z3020 57),Z6719,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4646 u127 127),(R Z7485 u80 80),(R u71 Z322 71)⟩,⟨(R Z1234 u84 84),Z5380,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2207,Z6076,Z2207,Z2207⟩,⟨Z3424,Z6818,Z3424,Z3424⟩⟩,⟨⟨(R u12 Z549 12),Z4983,(R Z7768 u116 116),(R u12 Z549 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5520 u93 93) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2453 u127 127),Z6292,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3644,Z6923,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1799,(R Z5686 u127 127),Z1799,Z1799⟩,⟨(R u126 Z2812 126),Z6502,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4054,(R Z7078 u80 80),Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z141,(R Z4372 u93 93),(R Z7276 u116 116),Z141⟩,⟨Z1118,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5872 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6744,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4730 u127 127),Z7542,(R u7 Z340 7)⟩,⟨Z1322,(R (R Z5422 u91 91) u93 93),Z1322,Z1322⟩,⟨Z2240,Z6124,Z2240,Z2240⟩,⟨Z3472,Z6847,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z565 12),Z5016,(R Z7813 u116 116),(R u12 Z565 12)⟩,⟨(R u1 Z1672 1),(R (R Z5576 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6334 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3712,Z6950,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,⟨Z2848,Z6554,Z2848,Z2848⟩,⟨(R Z4120 u127 127),(R Z7135 u116 116),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u20 20) u84 84),(R Z7188 u80 80),(R u65 Z21 65)⟩,⟨(R Z912 u84 84),(R (R Z5130 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1885,(R Z5783 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2939 57),Z6628,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z259,(R Z4467 u127 127),(R Z7405 u80 80),Z259⟩,⟨(R u71 Z1163 71),Z5255,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5998,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3320,Z6772,Z3320,Z3320⟩⟩,⟨⟨Z436,Z4928,Z7634,Z436⟩,⟨Z1407,(R (R Z5472 u91 91) u127 127),Z1407,Z1407⟩,⟨Z2282,Z6192,Z2282,Z2282⟩,⟨Z3546,(R Z6879 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5058 u20 20) u84 84) u91 91),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1743,(R Z5616 u127 127),Z1743,Z1743⟩,⟨Z2656,Z6398,Z2656,Z2656⟩,⟨Z3782,Z7040,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7220,(R u1 Z37 1)⟩,⟨Z1024,(R (R Z5151 u20 20) u84 84),Z1024,Z1024⟩,⟨(R (R Z1949 u46 46) u54 54),Z5814,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),(R Z6696 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z298,Z4591,(R Z7458 u80 80),Z298⟩,⟨Z1210,(R Z5337 u93 93),Z1210,Z1210⟩,⟨Z2166,Z6036,Z2166,Z2166⟩,⟨Z3372,Z6795,Z3372,Z3372⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4962 u91 91) u117 117),(R Z7728 u116 116),(R Z490 u76 76)⟩,⟨Z1560,(R (R Z5507 u91 91) u127 127),Z1560,Z1560⟩,⟨Z2417,Z6240,Z2417,Z2417⟩,⟨Z3593,Z6897,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5075 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,(R Z5659 u117 117),Z1764,Z1764⟩,⟨Z2677,Z6452,Z2677,Z2677⟩,⟨Z3854,Z7060,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4313 u91 91) u93 93),Z7257,(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5170 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z5858 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3031 57),(R Z6729 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4683,Z7503,(R u71 Z327 71)⟩,⟨(R u57 Z1251 57),Z5388,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2219,(R Z6094 u116 116),Z2219,Z2219⟩,⟨Z3439,Z6825,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z553 12),Z4991,Z7775,(R u12 Z553 12)⟩,⟨(R u64 Z1615 64),(R (R Z5531 u93 93) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2509 57),(R Z6304 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,Z6928,Z3651,Z3651⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨(R u126 Z2818 126),Z6510,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4063 u91 91),Z7085,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4392 u93 93),Z7289,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R (R Z5192 u20 20) u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2062 104),Z5960,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6749 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z4907 u20 20) u84 84) u93 93),Z7572,(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1339 u94 94),(R (R (R Z5427 u91 91) u93 93) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,Z6136,Z2245,Z2245⟩,⟨Z3498,Z6853,Z3498,Z3498⟩⟩,⟨⟨Z603,Z5021,Z7822,Z603⟩,⟨(R u65 Z1692 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R (R Z6344 u80 80) u116 116),Z2596,Z2596⟩,⟨Z3718,Z6961,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1845 104),Z5730,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6572,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7142,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4131 u20 20) u84 84) u91 91),Z7152,(R u1 Z7 1)⟩,⟨Z884,(R (R Z5118 u20 20) u84 84),Z884,Z884⟩,⟨Z1853,(R Z5751 u127 127),Z1853,Z1853⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6596 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4420 u93 93) u127 127),(R Z7298 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5221 u91 91) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z5972 u80 80),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u64 Z3220 64),Z6754,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4912 u20 20) u84 84),Z7591,(R u1 Z392 1)⟩,⟨Z1355,(R Z5434 u91 91),Z1355,Z1355⟩,⟨(R u12 Z2257 12),Z6160,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3506,Z6860,Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z5035 u127 127),(R Z7842 u116 116),Z620⟩,⟨(R u65 Z1701 65),Z5588,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6360,Z2611,Z2611⟩,⟨Z3738,Z6983,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4170 u20 20) u84 84),(R Z7194 u80 80),(R u65 Z26 65)⟩,⟨Z917,(R (R Z5136 u20 20) u84 84),Z917,Z917⟩,⟨Z1897,Z5791,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6646 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z271,Z4490,(R (R Z7421 u80 80) u116 116),Z271⟩,⟨(R u71 Z1172 71),Z5283,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z6008,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,(R Z6780 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4936 u127 127),(R Z7658 u116 116),Z459⟩,⟨(R (R Z1442 u84 84) u91 91),(R (R Z5484 u91 91) u117 117),(R (R Z1442 u84 84) u91 91),(R (R Z1442 u84 84) u91 91)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6204,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,Z6885,Z3564,Z3564⟩⟩,⟨⟨Z663,(R (R Z5063 u20 20) u84 84),Z663,Z663⟩,⟨Z1752,Z5640,Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z6412,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3806,Z7045,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4239 u117 117),Z7234,(R u1 Z42 1)⟩,⟨Z1044,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1044,Z1044⟩,⟨Z1957,(R Z5828 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z6708,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4610,(R Z7467 u80 80),(R u7 Z315 7)⟩,⟨Z1224,(R Z5362 u127 127),Z1224,Z1224⟩,⟨Z2186,Z6048,Z2186,Z2186⟩,⟨Z3380,Z6806,Z3380,Z3380⟩⟩,⟨⟨Z519,(R Z4968 u93 93),(R Z7739 u116 116),Z519⟩,⟨Z1577,(R Z5512 u93 93),Z1577,Z1577⟩,⟨(R u112 Z2428 112),Z6260,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3610,Z6903,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5080 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5668 u117 117),Z1787,Z1787⟩,⟨(R Z2690 u20 20),Z6480,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3864,(R Z7068 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4331 u91 91),Z7265,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5181 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5864 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3047 121),Z6736,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4711 u117 117),Z7513,(R u71 Z332 71)⟩,⟨Z1302,(R Z5413 u117 117),Z1302,Z1302⟩,⟨Z2226,Z6106,Z2226,Z2226⟩,⟨Z3447,(R Z6837 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z558 12),Z5000,(R Z7785 u116 116),(R u12 Z558 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5548 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6316 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3666,(R Z6937 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R Z5701 u127 127),Z1820,Z1820⟩,⟨Z2828,(R Z6526 u116 116),Z2828,Z2828⟩,⟨Z4079,Z7097,Z4079,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4139 u20 20) u84 84),Z7157,(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z5123 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R u104 Z1862 104),(R Z5757 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u64 Z2887 64),Z6604,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4440,(R (R Z7305 u80 80) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5984,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6758,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4917 u20 20) u84 84) u117 117),Z7598,(R u65 Z421 65)⟩,⟨Z1364,(R (R Z5439 u91 91) u117 117),Z1364,Z1364⟩,⟨Z2270,Z6172,Z2270,Z2270⟩,⟨Z3524,Z6865,Z3524,Z3524⟩⟩,⟨⟨Z626,(R Z5051 u117 117),Z626,Z626⟩,⟨Z1723,(R Z5597 u127 127),Z1723,Z1723⟩,⟨Z2619,Z6374,Z2619,Z2619⟩,⟨Z3756,(R Z6999 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4178 u20 20) u84 84),(R (R Z7200 u80 80) u116 116),(R u65 Z30 65)⟩,⟨Z943,(R (R Z5140 u20 20) u84 84),Z943,Z943⟩,⟨(R Z1921 u117 117),(R Z5807 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),Z6660,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z291,Z4530,(R Z7445 u80 80),Z291⟩,⟨Z1182,(R (R Z5309 u117 117) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6020,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z6785 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z483,Z4949,(R Z7671 u116 116),Z483⟩,⟨Z1461,(R (R Z5499 u91 91) u117 117),Z1461,Z1461⟩,⟨(R Z2342 u110 110),Z6220,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3570,Z6889,Z3570,Z3570⟩⟩,⟨⟨Z683,(R (R Z5068 u20 20) u84 84),Z683,Z683⟩,⟨Z1757,(R Z5646 u127 127),Z1757,Z1757⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3823,Z7050,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4260 u93 93),Z7248,(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),(R (R Z5162 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1966 104),(R (R Z5834 u117 117) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6715,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4632,(R Z7475 u80 80),(R u71 Z319 71)⟩,⟨(R Z1231 u84 84),Z5376,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2191,Z6060,Z2191,Z2191⟩,⟨Z3386,Z6814,Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4977 u93 93),Z7753,(R (R Z544 u76 76) u91 91)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5517 u93 93) u117 117),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u112 Z2434 112),Z6280,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3632,Z6918,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5085 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,Z5678,Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),Z6492,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,(R Z7073 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4356 u91 91) u117 117),Z7271,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R (R Z5185 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5869 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3091,Z6740,Z3091,Z3091⟩⟩,⟨⟨(R u7 Z336 7),(R Z4726 u127 127),Z7531,(R u7 Z336 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5418 u91 91) u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2237,Z6114,Z2237,Z2237⟩,⟨Z3469,Z6844,Z3469,Z3469⟩⟩,⟨⟨(R u12 Z562 12),Z5012,Z7799,(R u12 Z562 12)⟩,⟨Z1659,(R (R Z5562 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2560,(R Z6324 u80 80),Z2560,Z2560⟩,⟨Z3707,(R Z6942 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,Z5705,Z1827,Z1827⟩,⟨Z2836,Z6536,Z2836,Z2836⟩,⟨Z4091,Z7129,Z4091,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4148 u20 20) u84 84),(R Z7173 u80 80),(R u1 Z18 1)⟩,⟨Z909,(R (R Z5127 u20 20) u84 84),Z909,Z909⟩,⟨Z1874,Z5777,Z1874,Z1874⟩,⟨(R u104 Z2914 104),Z6620,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4462,(R Z7375 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5246 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6763,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4922 u91 91),Z7617,(R u65 Z428 65)⟩,⟨(R u12 Z1400 12),(R Z5459 u91 91),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2276,Z6180,Z2276,Z2276⟩,⟨Z3533,Z6871,Z3533,Z3533⟩⟩,⟨⟨Z647,(R Z5055 u127 127),Z647,Z647⟩,⟨Z1734,Z5608,Z1734,Z1734⟩,⟨Z2651,Z6386,Z2651,Z2651⟩,⟨Z3776,(R Z7032 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4184 u20 20) u84 84),Z7211,(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5147 u20 20) u84 84) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1931,(R Z5811 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,Z4556,(R Z7452 u80 80),Z295⟩,⟨(R Z1205 u20 20),(R Z5319 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6028,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3355,(R Z6790 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z487 u76 76),(R Z4953 u91 91),Z7706,(R Z487 u76 76)⟩,⟨Z1553,(R (R Z5503 u91 91) u117 117),Z1553,Z1553⟩,⟨Z2401,Z6232,Z2401,Z2401⟩,⟨Z3579,Z6893,Z3579,Z3579⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5072 u20 20) u84 84) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1761,Z5650,Z1761,Z1761⟩,⟨Z2671,(R Z6442 u116 116),Z2671,Z2671⟩,⟨Z3833,Z7056,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4279,Z7254,(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5167 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5853 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),Z6720,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4648 u127 127),(R (R Z7486 u80 80) u116 116),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R Z5381 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6078,Z2210,Z2210⟩,⟨Z3425,Z6821,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z550 12),(R Z4987 u117 117),Z7769,(R u12 Z550 12)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5524 u93 93),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z6294 u80 80),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3645,Z6924,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,Z5693,Z1805,Z1805⟩,⟨(R u126 Z2813 126),Z6504,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4055,(R (R Z7080 u80 80) u116 116),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4384 u93 93),Z7277,(R u12 Z152 12)⟩,⟨Z1121,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z1121,Z1121⟩,⟨(R u104 Z2057 104),Z5954,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6745,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4904 u20 20) u84 84),(R Z7544 u116 116),(R u7 Z342 7)⟩,⟨Z1328,(R (R Z5423 u91 91) u93 93),Z1328,Z1328⟩,⟨Z2241,Z6128,Z2241,Z2241⟩,⟨Z3473,Z6848,Z3473,Z3473⟩⟩,⟨⟨(R u12 Z566 12),Z5018,(R Z7815 u116 116),(R u12 Z566 12)⟩,⟨(R u1 Z1674 1),(R (R Z5577 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6336 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3713,Z6953,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z5720,Z1834,Z1834⟩,⟨Z2850,Z6560,Z2850,Z2850⟩,⟨(R (R Z4121 u20 20) u84 84),Z7137,(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4156 u20 20) u84 84),(R Z7189 u80 80),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R Z5132 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1888,Z5786,Z1888,Z1888⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,Z4470,(R Z7407 u80 80),Z267⟩,⟨(R u71 Z1165 71),Z5256,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z6000,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3321,Z6773,Z3321,Z3321⟩⟩,⟨⟨Z440,Z4929,Z7639,Z440⟩,⟨(R u12 Z1410 12),(R Z5473 u91 91),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u112 Z2285 112),Z6194,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3547,Z6880,Z3547,Z3547⟩⟩,⟨⟨Z652,(R (R (R Z5059 u20 20) u84 84) u93 93),Z652,Z652⟩,⟨Z1744,(R Z5624 u127 127),Z1744,Z1744⟩,⟨Z2657,Z6400,Z2657,Z2657⟩,⟨Z3783,Z7041,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4200 u93 93),Z7223,(R u1 Z38 1)⟩,⟨Z1025,(R (R Z5152 u20 20) u84 84),Z1025,Z1025⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5815 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6698,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4592,(R Z7461 u80 80),(R u7 Z304 7)⟩,⟨Z1212,Z5343,Z1212,Z1212⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨Z3373,Z6798,Z3373,Z3373⟩⟩,⟨⟨Z491,(R Z4963 u91 91),Z7733,Z491⟩,⟨Z1563,(R (R Z5508 u91 91) u127 127),Z1563,Z1563⟩,⟨(R Z2423 u48 48),Z6244,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3594,Z6898,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5076 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z5660,Z1765,Z1765⟩,⟨Z2678,Z6460,Z2678,Z2678⟩,⟨Z3858,Z7061,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4316 u91 91) u93 93),Z7258,(R u65 Z71 65)⟩,⟨Z1088,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),Z6731,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4691 u127 127),Z7506,(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),Z5391,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z6096 u116 116),Z2220,Z2220⟩,⟨Z3441,Z6826,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z554 12),Z4992,Z7778,(R u12 Z554 12)⟩,⟨(R u64 Z1616 64),(R Z5534 u93 93),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2512 57),(R Z6306 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3653,(R Z6930 u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1815,(R Z5697 u127 127),Z1815,Z1815⟩,⟨(R Z2821 u117 117),Z6512,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4064 u91 91),Z7087,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4402 u93 93),(R Z7292 u116 116),(R Z189 u76 76)⟩,⟨(R Z1127 u94 94),Z5205,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5962,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u126 Z3197 126),Z6750,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4908 u20 20) u84 84),Z7578,(R u71 Z366 71)⟩,⟨(R Z1340 u94 94),(R (R Z5429 u91 91) u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u12 Z2246 12),Z6144,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3500,(R Z6854 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z606,Z5027,(R Z7828 u116 116),Z606⟩,⟨(R u65 Z1694 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z6348 u80 80),Z2605,Z2605⟩,⟨Z3719,Z6973,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R Z5739 u117 117),Z1846,Z1846⟩,⟨(R (R Z2873 u117 117) u127 127),Z6576,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4126 u20 20) u84 84),(R Z7143 u116 116),(R (R Z4126 u20 20) u84 84),(R (R Z4126 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38893 ok38893)
