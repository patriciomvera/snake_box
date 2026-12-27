import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s27712 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 4832264216) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 8412634131997808754742) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396576851988690042896) (lf 118759067680816) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1941725)) (node (node (lf 81605370723245044590002182) (lf 819740897712701468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 8486457142587358347328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 7969759128750899150860) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 1053936877918650412) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581239) (lf 8486529206778466173004) (lf 1581239) (lf 1581239)) (node (lf 15772442819) (lf 7969741127546529169444) (lf 15772442819) (lf 15772442819)) (lf 112159246352395)) (node (node (lf 35736342732825) (lf 918839882200645684) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 90169885884436) (lf 48933166964805) (lf 48933166964805)) (lf 1958123) (lf 1116994971498381370))) (node (node (node (lf 7158066364012550996100) (lf 1026920777309929496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 136351656640566) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 114362497499206) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 2214731789) (lf 7822257242551085383708) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 9150620994035402981440) (lf 101717107957911) (lf 101717107957911)) (node (lf 16644776148) (lf 7674539170375017906196) (lf 16644776148) (lf 16644776148)) (lf 3424597)) (node (node (lf 50031738724379) (lf 105564659515436) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115221553312) (lf 8486484176279750525014) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892455) (lf 7231889380094826070054) (lf 1892455) (lf 1892455)) (lf 1105944)) (node (node (lf 11476967587) (lf 1035940071326974004) (lf 11476967587) (lf 11476967587)) (node (lf 8634058123378647646346) (lf 101165136543766) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 15906513073) (lf 13691314252))) (node (node (node (lf 319495) (lf 954875276826345496) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1035930175722291258) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 7305577262904345001996) (lf 121510330671253) (lf 121510330671253)) (lf 3244321)) (node (node (lf 10134659219) (lf 1053928081825792028) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 981902372551442504) (lf 3825655833) (lf 3825655833)) (node (lf 999920078253867210) (lf 5903651740395191353366) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506533)) (node (node (lf 18143888236557) (lf 8043735273822407524396) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 136354743648356) (lf 1613893) (lf 1613893)) (node (lf 2040039) (lf 7674728341350577111096) (lf 2040039) (lf 2040039)) (lf 1053928084040663068)) (node (node (lf 94569074278532) (lf 15301640244) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 107762877497376) (lf 112713566560397) (lf 112713566560397)) (lf 2023603) (lf 14630871130))) (node (node (node (lf 81000833945388945089052676) (lf 15435874328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 963875879145504832) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 7674539165976971395084) (lf 122610110882003) (lf 122610110882003)) (lf 3424565)) (node (node (lf 117108525670533) (lf 125354795368476) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 1053968763756265544) (lf 16644513974) (lf 16644513974)) (node (lf 14967070927) (lf 7305631313796454940698) (lf 14967070927) (lf 14967070927)) (lf 3424627)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 1103500667370799146) (lf 954875284410613892) (lf 954875284410613892)) (lf 1071985919098699946) (lf 1138740)) (node (node (lf 3825524773) (lf 8043645207327418089526) (lf 3825524773) (lf 3825524773)) (node (lf 6376005711) (lf 101166210285606) (lf 6376005711) (lf 6376005711)) (lf 16712130791) (lf 963856087935844376)))) (node (node (node (node (lf 1204357) (lf 125351036878872) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 8486457137089800208438) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912791199888) (lf 111063023042616) (lf 114912791199888) (lf 114912791199888)) (lf 1958111)) (node (node (lf 1433745) (lf 1035913683047710748) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 9150548936441364922432) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 7674674273965792755724) (lf 66526426882121) (lf 66526426882121)) (lf 3342663)) (node (node (lf 18143619768341) (lf 7896026213243641315372) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532079) (lf 9150548947436481200212) (lf 1532079) (lf 1532079)) (node (lf 195719848542276) (lf 6789194542823244169252) (lf 195719848542276) (lf 195719848542276)) (lf 9060122648)) (node (node (lf 106113677910173) (lf 1026926274868150324) (lf 106113677910173) (lf 106113677910173)) (node (lf 1477229061658452038) (lf 107762072190996) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 1958095) (lf 1026926277217255488))) (node (node (node (lf 4630618117) (lf 1116994970222805016) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 864793387868880954) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 118760812511306) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326223)) (node (node (lf 5436088337) (lf 8486340029205837201436) (lf 5436088337) (lf 5436088337)) (node (lf 12282388647) (lf 13690830920) (lf 12282388647) (lf 12282388647)) (node (lf 1558297154224275482) (lf 7305631310497920057364) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359063)) (node (node (lf 102814874558611) (lf 9150449846254446313516) (lf 102814874558611) (lf 102814874558611)) (node (lf 5570617411) (lf 128657222615126) (lf 5570617411) (lf 5570617411)) (node (lf 13208400238163494748198) (lf 7969885243834116915238) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 128652189450264)) (node (node (lf 12013854883) (lf 14227767348) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 114359276273686) (lf 44535388921869) (lf 44535388921869)) (lf 974931) (lf 1117004867103031372))) (node (node (node (lf 1630343) (lf 963886874261880856) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 9150503897146556252218) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 6051207673089068548108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3408169)) (node (node (lf 10403111059) (lf 7896161312436369653788) (lf 10403111059) (lf 10403111059)) (node (lf 35737953542169) (lf 14630469704) (lf 35737953542169) (lf 35737953542169)) (node (lf 999919527894007962) (lf 6789122477532624715798) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424615)) (node (node (lf 1279038238836817932) (lf 8634031084182186917932) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 9150621013826612281444) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 7969930289725995352120) (lf 61030076604459) (lf 61030076604459)) (lf 11543830572)) (node (node (lf 1026915284114751620) (lf 1053967664244621364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 118757993938976) (lf 121510062301325) (lf 121510062301325)) (lf 1108019663920054450) (lf 1117012563684425818))) (node (node (node (lf 112709673787525) (lf 1053968763756265496) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686289) (lf 1053947873035092032) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 7305631306099873546252) (lf 122610110881943) (lf 122610110881943)) (lf 3359031)) (node (node (lf 116558232961156) (lf 8486529180390187106332) (lf 116558232961156) (lf 116558232961156)) (node (lf 172627285393450) (lf 8486457149184428113996) (lf 172627285393450) (lf 172627285393450)) (node (lf 1004422578034032798) (lf 6272631660065350516762) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3252619)) (node (node (lf 6375596055) (lf 954863182198259764) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 84671790792716) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15906726061) (lf 136348770959412)) (node (node (lf 162731479318564) (lf 9150449851752004452406) (lf 162731479318564) (lf 162731479318564)) (node (lf 7449731143) (lf 114360350015526) (lf 7449731143) (lf 7449731143)) (lf 2023639) (lf 1035913683047514136)))) (node (node (node (node (lf 1335431) (lf 837769590141796376) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 130854232637496) (lf 6107619411) (lf 6107619411)) (lf 3227907)) (node (node (lf 1695883) (lf 819740898920677404) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 125357211287616) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972287513) (lf 5682272796012252938260) (lf 48933972287513) (lf 48933972287513)) (lf 3391821)) (node (node (lf 48930482233367) (lf 837764093523214380) (lf 48930482233367) (lf 48930482233367)) (node (lf 864793395251757214) (lf 128657088397396) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 195719848296484) (lf 7231952429390097743908) (lf 195719848296484) (lf 195719848296484)) (lf 102263909990424)) (node (node (lf 105563922088092) (lf 116553870278708) (lf 105563922088092) (lf 105563922088092)) (node (lf 129206509478091) (lf 118757188632596) (lf 129206509478091) (lf 129206509478091)) (lf 16040943791) (lf 112159514787912))) (node (node (node (lf 11074117765) (lf 1026926274868150296) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 8486367067296275890234) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237843) (lf 130855843250256) (lf 121510599237843) (lf 121510599237843)) (lf 3277079)) (node (node (lf 14026940557) (lf 8633941003393546321948) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 1117004865827602504) (lf 1515577) (lf 1515577)) (node (lf 122610379350219) (lf 6493992585651732906004) (lf 122610379350219) (lf 122610379350219)) (lf 3490139)) (node (node (lf 120409073868947) (lf 1026915279751938092) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161584323) (lf 9150639020528540401750) (lf 14161584323) (lf 14161584323)) (node (lf 16040911047) (lf 7969822195638356869162) (lf 16040911047) (lf 16040911047)) (lf 864776899422322716)) (node (node (lf 8338730055520019054755) (lf 1117009263874179124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104460) (lf 101165404979226) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 679987) (lf 14228217940))) (node (node (node (lf 614411) (lf 1053958868151468056) (lf 614411) (lf 614411)) (node (lf 1433767) (lf 9150548933142830039098) (lf 1433767) (lf 1433767)) (node (lf 52232775720983) (lf 7674521151578461880332) (lf 52232775720983) (lf 52232775720983)) (lf 3244331)) (node (node (lf 14161240211) (lf 8486457122796149047324) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 1117012562409111624) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832804045) (lf 7231862349700968775702) (lf 14832804045) (lf 14832804045)) (lf 3391851)) (node (node (lf 121506840682645) (lf 119858310889516) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289283) (lf 16443179064) (lf 117111747289283) (lf 117111747289283)) (lf 131407546245323) (lf 1116987274916986924)) (node (node (lf 6912663591) (lf 837769591081353270) (lf 6912663591) (lf 6912663591)) (node (lf 8707854109071898132676) (lf 101166076067876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023543) (lf 15704612970))) (node (node (node (lf 95118293049477) (lf 7084324429206577840156) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 8412634137495366893632) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 7969732107153134878732) (lf 122609976631495) (lf 122609976631495)) (lf 3522871)) (node (node (lf 47832447000599) (lf 9150638988642703196188) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824107) (lf 9150548943038434689100) (lf 12550824107) (lf 12550824107)) (node (lf 7181492323) (lf 6789140497428692369440) (lf 7181492323) (lf 7181492323)) (lf 3449251)) (node (node (lf 14966595743) (lf 1026920777309929524) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 96766418878476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906676941) (lf 12214919222)) (node (node (lf 90067113590792198824411146) (lf 981884780365283382) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 101166478721066) (lf 16040730831) (lf 16040730831)) (lf 16577650871) (lf 94562832187416)))) (node (node (node (node (lf 1597579) (lf 954863182198259736) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 119858981978166) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 118760409858116) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (node (lf 11437512781245968695318) (lf 8486529200181396406336) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 136354006221012) (lf 6272586620770541846548) (lf 136354006221012) (lf 136354006221012)) (lf 3211601)) (node (node (lf 48932092846101) (lf 7527136367765052981292) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526449) (lf 8634112170965712289876) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 7453367401470543560740) (lf 15906676933) (lf 15906676933)) (lf 116557561364504)) (node (node (lf 2617548835) (lf 125351037042740) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 87970996813846) (lf 129207314768067) (lf 129207314768067)) (lf 1958065) (lf 1105992))) (node (node (node (lf 13221798021) (lf 589848) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 963872580610621498) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510330785941) (lf 6051198665889813790732) (lf 121510330785941) (lf 121510330785941)) (lf 3490077)) (node (node (lf 936845490254913676) (lf 981870486714122268) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 66524279136309) (lf 1026937269984591944) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066955) (lf 7969822183543728963604) (lf 122610245066955) (lf 122610245066955)) (lf 3375461)) (node (node (lf 8043618171440365453450) (lf 112161729380396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235342531) (lf 136354072559706) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 7969822198936891752496) (lf 131407143526599) (lf 131407143526599)) (lf 981870490002604060)) (node (node (lf 6778429477) (lf 1117010363385823284) (lf 6778429477) (lf 6778429477)) (node (lf 121510062301387) (lf 90170691190816) (lf 121510062301387) (lf 121510062301387)) (lf 2007251) (lf 981902375839809622))) (node (node (node (lf 1663115) (lf 14630469656) (lf 1663115) (lf 1663115)) (node (lf 3288719405) (lf 136351925076026) (lf 3288719405) (lf 3288719405)) (node (lf 65426780905495) (lf 6272586616372495335436) (lf 65426780905495) (lf 65426780905495)) (lf 3457325)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 16643981384) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 6051252716781923729434) (lf 1826911) (lf 1826911)) (lf 3309935)) (node (node (lf 990879889489084564) (lf 126455380754476) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289221) (lf 1103472078054785036) (lf 117111747289221) (lf 117111747289221)) (lf 1071986469458690250) (lf 105562176487476)) (node (node (lf 1035927981061849222) (lf 864791188845625398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 114360215797796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679) (lf 1117021359777448042))) (node (node (node (lf 7526974222789667537028) (lf 94568469331996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 7896161332227578953792) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 8191102043237306908684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473723)) (node (node (lf 118208171532435) (lf 954857684640104492) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953542839) (lf 125358016593996) (lf 12953542839) (lf 12953542839)) (node (lf 15369789603) (lf 7969885240535582031904) (lf 15369789603) (lf 15369789603)) (lf 3187075)) (node (node (lf 1302679) (lf 12482723892) (lf 1302679) (lf 1302679)) (node (lf 1035945575395639430) (lf 118756651761676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 61030076833871) (lf 12482723847)) (node (node (lf 102816082665643) (lf 1053942375476953142) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 107763951239216) (lf 14966972615) (lf 14966972615)) (lf 16711884985) (lf 1035922479140667416))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117653515960344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 9150503894947532996662) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396576851988690042896) (lf 130853695766576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16376496348)) (node (node (lf 1187979) (lf 85766739230748) (lf 1187979) (lf 1187979)) (node (lf 1387139475112869924) (lf 8634031095177303195712) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 48934106603593) (lf 7969786150348663422988) (lf 48934106603593) (lf 48934106603593)) (lf 3195205)) (node (node (lf 963870385950048390) (lf 1116987273641361452) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581231) (lf 9150611993433217990732) (lf 1581231) (lf 1581231)) (node (lf 15772442787) (lf 6789167521225479897124) (lf 15772442787) (lf 15772442787)) (lf 1105931)) (node (node (lf 87045020344130017658339344) (lf 954868679756480564) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933703852103) (lf 91269397528596) (lf 48933703852103) (lf 48933703852103)) (lf 16040943823) (lf 954868683179196480))) (node (node (node (lf 1089541) (lf 1035927976698888216) (lf 1089541) (lf 1089541)) (node (lf 97318390292621) (lf 8486529194683838267446) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 118760544075846) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 3288473613) (lf 7896044218846057807900) (lf 3288473613) (lf 3288473613)) (node (lf 12416639143) (lf 954875276826345544) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 6051252713483388846100) (lf 1794139) (lf 1794139)) (lf 3473749)) (node (node (lf 85231410240267290920763402) (lf 8412580083304722071596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 9150566962934502342742) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 7453277330577507614758) (lf 61029808136231) (lf 61029808136231)) (lf 1138712)) (node (node (lf 12013838499) (lf 1053954470104891444) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 107762206408726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1712305) (lf 13691347020))) (node (node (node (lf 581639) (lf 13690830872) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1053944574500208698) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 7453151215494289850380) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089)) (node (node (lf 10403094675) (lf 1116978477548503068) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 14362001480) (lf 8120639543) (lf 8120639543)) (node (lf 999920078253867162) (lf 6051225692985136201750) (lf 999920078253867162) (lf 999920078253867162)) (lf 3539301)) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734143692867) (lf 128658296356966) (lf 46734143692867) (lf 46734143692867)) (node (lf 2040037) (lf 7969876246530466807864) (lf 2040037) (lf 2040037)) (lf 1116978478823964700)) (node (node (lf 125355869642914) (lf 15435874356) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849485) (lf 108862389141536) (lf 121509793849485) (lf 121509793849485)) (lf 1859795) (lf 1026940571136852058))) (node (node (node (lf 81000834017446539126980612) (lf 15704342552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 981890277923422272) (lf 12953460911) (lf 12953460911)) (node (lf 119311441748167) (lf 6051252709085342334988) (lf 119311441748167) (lf 119311441748167)) (lf 3473717)) (node (node (lf 85771907383428) (lf 126454307012636) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 1117021358502264904) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070879) (lf 7453205266386399789082) (lf 14967070879) (lf 14967070879)) (lf 3473779)) (node (node (lf 2214846487) (lf 9150638997438796218412) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878448541828) (lf 1103500668310323256) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941739) (lf 125353654517812)) (node (node (lf 3825606695) (lf 105565330604086) (lf 3825606695) (lf 3825606695)) (node (lf 7449747535) (lf 107763280150566) (lf 7449747535) (lf 7449747535)) (lf 16712130775) (lf 981870486713761816)))) (node (node (node (node (lf 1335429) (lf 126450682724376) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 8634031089679745056822) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728595) (lf 114361557975096) (lf 1728595) (lf 1728595)) (lf 16510730462)) (node (node (lf 1695889) (lf 1053928081825628188) (lf 1695889) (lf 1695889)) (node (lf 1387139475112755220) (lf 119859653066816) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106505241) (lf 7969822179145682452492) (lf 48934106505241) (lf 48934106505241)) (lf 3457353)) (node (node (lf 31337759301653) (lf 100067101294636) (lf 31337759301653) (lf 31337759301653)) (node (lf 1532063) (lf 119860995244116) (lf 1532063) (lf 1532063)) (node (lf 195719848542244) (lf 7305703376888051138596) (lf 195719848542244) (lf 195719848542244)) (lf 9328558104)) (node (node (lf 106113677893777) (lf 1035933474257109044) (lf 106113677893777) (lf 106113677893777)) (node (lf 1663051) (lf 108861583835156) (lf 1663051) (lf 1663051)) (lf 1958063) (lf 1035933476740448320))) (node (node (node (lf 2483200005) (lf 105557948629016) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 7527136375461634375738) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522515988) (lf 122059347443786) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162391)) (node (node (lf 5436219409) (lf 7527136358968959959068) (lf 5436219409) (lf 5436219409)) (node (lf 12282388631) (lf 1026932871938015304) (lf 12282388631) (lf 12282388631)) (node (lf 1558297154224209946) (lf 7453205263087864905748) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359067)) (node (node (lf 120407060603027) (lf 918828887084433452) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 136353804124246) (lf 6644359235) (lf 6644359235)) (node (lf 16040911075) (lf 6789194546121779052586) (lf 16040911075) (lf 16040911075)) (lf 774704907143184412)) (node (node (lf 15235080355) (lf 1026937269984591924) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 118757322850326) (lf 42336231399437) (lf 42336231399437)) (lf 974899) (lf 963886877550231636))) (node (node (node (lf 106507) (lf 14227767320) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 6272568601973985820684) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3457321)) (node (node (lf 12013723795) (lf 8043735265026314502172) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 1026940568519524424) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853205) (lf 6272631657866327261206) (lf 14832853205) (lf 14832853205)) (lf 3457383)) (node (node (lf 121506840682651) (lf 9150539918246993887276) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734143692805) (lf 9150639028225121796196) (lf 46734143692805) (lf 46734143692805)) (node (lf 1630363545429098570) (lf 8191327247407931654200) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 11543863340)) (node (node (lf 125355869642884) (lf 1117018059967332404) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323533) (lf 91270471270436) (lf 130306155323533) (lf 130306155323533)) (lf 2040053) (lf 15301927012))) (node (node (node (lf 95118293082253) (lf 1117021358502264856) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460881) (lf 7822338327135587500096) (lf 12953460881) (lf 12953460881)) (node (lf 135804250415303) (lf 7453205258689818394636) (lf 135804250415303) (lf 135804250415303)) (lf 3408183)) (node (node (lf 954848892909928580) (lf 8634103132980131954716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 172627285393434) (lf 9150539935839179931724) (lf 172627285393434) (lf 172627285393434)) (node (lf 1859683) (lf 8191102050933888303130) (lf 1859683) (lf 1859683)) (lf 3375481)) (node (node (lf 10805829787) (lf 963870381587218484) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 87970325725196) (lf 1630279) (lf 1630279)) (lf 1941733) (lf 864791193073483830)) (node (node (lf 162731479400484) (lf 918834384642572342) (lf 162731479400484) (lf 162731479400484)) (node (lf 14027448523) (lf 118758396592166) (lf 14027448523) (lf 14027448523)) (lf 2023607) (lf 1053928081825431576)))) (node (node (node (node (lf 1597575) (lf 864791188308672536) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 8412679167994082541622) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 108864805060676) (lf 14430150867) (lf 14430150867)) (lf 3547567)) (node (node (lf 1302663) (lf 7527091322972686172188) (lf 1302663) (lf 1302663)) (node (lf 65424633159703) (lf 126456722931776) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426865689) (lf 5903633724897170210836) (lf 66526426865689) (lf 66526426865689)) (lf 3440973)) (node (node (lf 48932092846103) (lf 7822257251347178405932) (lf 48932092846103) (lf 48932092846103)) (node (lf 1581121) (lf 136353669906516) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 7305739405685070168100) (lf 15369789637) (lf 15369789637)) (lf 105562176487448)) (node (node (lf 864779649745649808) (lf 117653516124212) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 120410282221763) (lf 122055723565076) (lf 120410282221763) (lf 120410282221763)) (lf 16040911055) (lf 117656804573256))) (node (node (node (lf 13221601413) (lf 1116998268757737496) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 9150449853951027707962) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530437) (lf 122060286967896) (lf 119311307530437) (lf 119311307530437)) (lf 3408153)) (node (node (lf 11879587985) (lf 9150449837458353291292) (lf 11879587985) (lf 11879587985)) (node (lf 35737953558581) (lf 963886874261880904) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610379350171) (lf 7969732111551181389844) (lf 122610379350171) (lf 122610379350171)) (lf 3277151)) (node (node (lf 6862900449933387776138) (lf 1035922479140896812) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235326147) (lf 125358956118106) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 8191183124523274141738) (lf 16040911015) (lf 16040911015)) (lf 918820095219302428)) (node (node (lf 1351717) (lf 981902372551442484) (lf 1351717) (lf 1351717)) (node (lf 1495237412451287052) (lf 108861986488346) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1666396739890462770) (lf 1035944471856726100))) (node (node (node (lf 1155211) (lf 1117009263874179096) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 8191029985643268849676) (lf 48934106488855) (lf 48934106488855)) (lf 3260715)) (node (node (lf 7748434236364146507923) (lf 8634031075386093895708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543129) (lf 15301640264) (lf 4362543129) (lf 4362543129)) (node (lf 14832803997) (lf 6494019608349008805910) (lf 14832803997) (lf 14832803997)) (lf 3441003)) (node (node (lf 121506840682637) (lf 8486484153190006341676) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311491) (lf 16443293766) (lf 125907840311491) (lf 125907840311491)) (lf 131407411962059) (lf 100064618266676)) (node (node (lf 88859811120685952352403462) (lf 7527109351664846848054) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 107763145932836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147495) (lf 16644104312))) (node (node (node (lf 112711552835717) (lf 774704902646890524) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 8486421113790339317824) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 6789149493632830849036) (lf 122609976631447) (lf 122609976631447)) (lf 3359035)) (node (node (lf 84022336846697872777953286) (lf 864785690750517292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824091) (lf 119860458373196) (lf 12550824091) (lf 12550824091)) (node (lf 15504023779) (lf 7305739403486046912544) (lf 15504023779) (lf 15504023779)) (lf 3473785)) (node (node (lf 10671579287) (lf 1035927976698888244) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 101164465455116) (lf 127008023044291) (lf 127008023044291)) (lf 15906676909) (lf 12214951990)) (node (node (lf 90068884478223274941366282) (lf 12214403126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 108863060230186) (lf 13893198023) (lf 13893198023)) (lf 2039929) (lf 954857684640038936)))) (node (node (node (node (lf 1335443) (lf 963870381587218456) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458404) (lf 125356540198966) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698602707) (lf 122058944790596) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 1695919) (lf 8486322014807327686684) (lf 1695919) (lf 1695919)) (node (lf 93696104703966975552176150) (lf 8634103152771341254720) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564376788) (lf 6789095454835348815892) (lf 14564376788) (lf 14564376788)) (lf 3244369)) (node (node (lf 48932092911641) (lf 7822284272944942678060) (lf 48932092911641) (lf 48932092911641)) (node (lf 12953526433) (lf 9150621005030519259220) (lf 12953526433) (lf 12953526433)) (node (lf 15906676901) (lf 7969885242734605287460) (lf 15906676901) (lf 15906676901)) (lf 117656804573208)) (node (node (lf 2885984291) (lf 126450682888244) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 90170020102166) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040730801) (lf 1138760))) (node (node (node (lf 882795696851353733) (lf 125351037042712) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288719403) (lf 981886979388538938) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 6272559594774731063308) (lf 121510599237829) (lf 121510599237829)) (lf 3522845)) (node (node (lf 1543675923) (lf 10469572636) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 1035944469373550664) (lf 4362543159) (lf 4362543159)) (node (lf 122610245066907) (lf 7453367392674450538516) (lf 122610245066907) (lf 122610245066907)) (lf 3391845)) (node (node (lf 8043618172539877081226) (lf 8486421102795223040044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161633475) (lf 8634112174264247173210) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 8191183127821809025072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10470088732)) (node (node (lf 55528894341157) (lf 14630469684) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 91270202834976) (lf 114912724082829) (lf 114912724082829)) (lf 2007219) (lf 14362402902))) (node (node (node (lf 1155085) (lf 1035947767908483096) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 9150611983537613340730) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 6789095450437302304780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522861)) (node (node (lf 46732801155093) (lf 8412679153700431380508) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886417590) (lf 1035953265466703944) (lf 12886417590) (lf 12886417590)) (node (lf 12913148743045081579550) (lf 6125039693076896153626) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3482023)) (node (node (lf 990879889489084556) (lf 128654404042796) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311429) (lf 1103500665894404116) (lf 125907840311429) (lf 125907840311429)) (lf 1071986469458690218) (lf 116557561364532)) (node (node (lf 1035927981531652230) (lf 7527136373262611120182) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898083468) (lf 118758262374436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798647) (lf 774704900767711256))) (node (node (node (lf 7527046280383705464964) (lf 8412490002516081475612) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 8043735284817523802176) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 6789167508031340363788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3506491)) (node (node (lf 118209782145171) (lf 981879282806980652) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953542831) (lf 126457528238156) (lf 12953542831) (lf 12953542831)) (node (lf 15772475619) (lf 6272640672762163413028) (lf 15772475619) (lf 15772475619)) (lf 3219847)) (node (node (lf 14966579351) (lf 1035930175722176564) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575865442438) (lf 82473304375316) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13503516619794991923246) (lf 12482723851)) (node (node (lf 129204361732267) (lf 7822338321638029361206) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 108863462883376) (lf 16040714439) (lf 16040714439)) (lf 1121531563521802424) (lf 1116987273641295896))))) (node (node (node (node (node (lf 1106053) (lf 119852807651352) (lf 1106053) (lf 1106053)) (node (lf 129205167022243) (lf 8043735279319965663286) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448525) (lf 107764488110136) (lf 14027448525) (lf 14027448525)) (lf 2023663)) (node (node (lf 1187975) (lf 10469408796) (lf 1187975) (lf 1187975)) (node (lf 1387139475112869908) (lf 9150539929242110165056) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 66526426882133) (lf 7231952416195958210572) (lf 66526426882133) (lf 66526426882133)) (lf 3211591)) (node (node (lf 963870386419851398) (lf 7084369473998944649260) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581215) (lf 9150639015030982262860) (lf 1581215) (lf 1581215)) (node (lf 8634112179769926238370) (lf 7453250307880231714852) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 85770966892568)) (node (node (lf 10625473221738958618640) (lf 981890277923356724) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852101) (lf 96766955749396) (lf 48933703852101) (lf 48933703852101)) (lf 16040943791) (lf 963875882433953856))) (node (node (node (lf 1409392645) (lf 102259413696536) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 9150611981338590085174) (lf 130304007577771) (lf 130304007577771)) (node (lf 8043744303020015894674) (lf 130855172161606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260687)) (node (node (lf 5435957261) (lf 102265050841116) (lf 5435957261) (lf 5435957261)) (node (lf 12416639127) (lf 963882476215304264) (lf 12416639127) (lf 12416639127)) (node (lf 52232909840411) (lf 6272613642368306118676) (lf 52232909840411) (lf 52232909840411)) (lf 3490133)) (node (node (lf 87421711769747) (lf 8486367059599694495788) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 125358687682646) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219142) (lf 7453367402570055188518) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 125353386082328)) (node (node (lf 15235063971) (lf 1117004865827602484) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 108861718052886) (lf 1679437) (lf 1679437)) (lf 130857723101360) (lf 1035940073810214988))) (node (node (node (lf 1237127) (lf 1035940071326973976) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 1116994970222919738) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 7674512144379207122956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227943)) (node (node (lf 12013707411) (lf 8633995046589074866204) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1026938369496236104) (lf 66524279136281) (lf 66524279136281)) (node (lf 999920078253801626) (lf 6272586621870053474326) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359079)) (node (node (lf 18143888187405) (lf 8412670155297269645356) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412161093) (lf 136354877866086) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644882660) (lf 7969885253729721565240) (lf 16644882660) (lf 16644882660)) (lf 963864887586111532)) (node (node (lf 1026915284114751620) (lf 15704342580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301381) (lf 111061412429856) (lf 121510062301381) (lf 121510062301381)) (lf 1859763) (lf 1035947770391609434))) (node (node (node (lf 81000834017453136398098442) (lf 16643981336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 106114751766673) (lf 12885491776) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110881991) (lf 6272613637970259607564) (lf 122610110881991) (lf 122610110881991)) (lf 3506485)) (node (node (lf 954848892909928580) (lf 128653330300956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 7896161338824648720460) (lf 16644571321) (lf 16644571321)) (node (lf 14967038159) (lf 7674566195271317061658) (lf 14967038159) (lf 14967038159)) (lf 3506547)) (node (node (lf 6375612447) (lf 100060390408244) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 81373255860236) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726117) (lf 128652189450292)) (node (node (lf 3825606693) (lf 8412580088802280210486) (lf 3825606693) (lf 3825606693)) (node (lf 5302214727) (lf 108862791794726) (lf 5302214727) (lf 5302214727)) (lf 16712130743) (lf 10469212184)))) (node (node (node (node (lf 1597573) (lf 128649974415384) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 9150539923744552026166) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839167571) (lf 118759604551736) (lf 5839167571) (lf 5839167571)) (lf 991297)) (node (node (lf 1302667) (lf 1116978477548339228) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 8486484164185122619456) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 8191183108030599725068) (lf 66526426882073) (lf 66526426882073)) (lf 3490121)) (node (node (lf 48929945346069) (lf 8412535047308448284716) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499311) (lf 125358553464916) (lf 1499311) (lf 1499311)) (node (lf 1603336999258325028) (lf 7453277329477995986980) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 100064618266648)) (node (node (lf 864779649745649808) (lf 1116998268757737524) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979623499) (lf 111060607123476) (lf 58829979623499) (lf 58829979623499)) (lf 16040943847) (lf 1053947874981527616))) (node (node (node (lf 4630683653) (lf 981890277923356696) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 8043645209526441345082) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531270608053633044) (lf 130855440597066) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211543)) (node (node (lf 10805715085) (lf 105563585773596) (lf 10805715085) (lf 10805715085)) (node (lf 16577388695) (lf 1035940071326974024) (lf 16577388695) (lf 16577388695)) (node (lf 1558295504352788506) (lf 7674566191972782178324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391835)) (node (node (lf 120409073885339) (lf 954857684640268332) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 8486529212276024311894) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 7969786166841337839658) (lf 15504007367) (lf 15504007367)) (lf 85771235524636)) (node (node (lf 12013887651) (lf 1035944469373550644) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 87971265249306) (lf 44535388872717) (lf 44535388872717)) (lf 811091) (lf 963886877818667092))) (node (node (node (lf 221195) (lf 1026937269984591896) (lf 221195) (lf 221195)) (node (lf 1433771) (lf 9150539925943575281722) (lf 1433771) (lf 1433771)) (node (lf 1761367) (lf 6493929530858903093260) (lf 1761367) (lf 1761367)) (lf 3522857)) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 1035947767908483144) (lf 3825639449) (lf 3825639449)) (node (lf 14832853197) (lf 6493992586751244533782) (lf 14832853197) (lf 14832853197)) (lf 3539303)) (node (node (lf 121506572230797) (lf 117659287601196) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 16442884116) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098538) (lf 8781623057767711047736) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1035922481624170540)) (node (node (lf 1368103) (lf 1053968763756265524) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 93469494558756) (lf 121509793800333) (lf 121509793800333)) (lf 2007269) (lf 15301959780))) (node (node (node (lf 112710479126669) (lf 774704901304713244) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 8043699256020504772672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119311441649815) (lf 7674566187574735667212) (lf 119311441649815) (lf 119311441649815)) (lf 3424567)) (node (node (lf 116558702747780) (lf 9150611967044938924060) (lf 116558702747780) (lf 116558702747780)) (node (lf 172627285327898) (lf 117661435084876) (lf 172627285327898) (lf 172627285327898)) (node (lf 6913040483) (lf 6789167515727921758234) (lf 6913040483) (lf 6913040483)) (lf 3408249)) (node (node (lf 10805829783) (lf 981884780365135924) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 90169349013516) (lf 56630687899719) (lf 56630687899719)) (lf 1941709) (lf 100064618414134)) (node (node (lf 1400875) (lf 954863182198407222) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 130853024677926) (lf 14027448519) (lf 14027448519)) (lf 16577781975) (lf 1116978477548142616)))) (node (node (node (node (lf 1204363) (lf 100060390408216) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 8486466144289054965814) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 111063828348996) (lf 14698586323) (lf 14698586323)) (lf 3383707)) (node (node (lf 1695879) (lf 7822239228152575868956) (lf 1695879) (lf 1695879)) (node (lf 11437233557518980268054) (lf 128655746220096) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 66526426767385) (lf 6051225691885624573972) (lf 66526426767385) (lf 66526426767385)) (lf 3490125)) (node (node (lf 31338296188949) (lf 102266124582956) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953509409) (lf 8634103163766457532500) (lf 35737953509409) (lf 35737953509409)) (node (lf 15369789605) (lf 7969822192339821985828) (lf 15369789605) (lf 15369789605)) (lf 9060286488)) (node (node (lf 105563922088080) (lf 119852807815220) (lf 105563922088080) (lf 105563922088080)) (node (lf 129207314784459) (lf 130851816718356) (lf 129207314784459) (lf 129207314784459)) (lf 1958125) (lf 117657073008712))) (node (node (node (lf 11074183301) (lf 112155286896664) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907596) (lf 918836583665827898) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 130856380121176) (lf 119311307530389) (lf 119311307530389)) (lf 3277083)) (node (node (lf 14027071633) (lf 954848888547246108) (lf 14027071633) (lf 14027071633)) (node (lf 3825655861) (lf 981901273039798344) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439179) (lf 7969741118750436147220) (lf 121510733439179) (lf 121510733439179)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 1053936877918814252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 126458467762266) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 7453367404769078444074) (lf 16577781959) (lf 16577781959)) (lf 954848892238331932)) (node (node (lf 3557138469) (lf 14362001460) (lf 3557138469) (lf 3557138469)) (node (lf 1495239061920055308) (lf 111061009776666) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023669) (lf 1053958870366240852))) (node (node (node (lf 1269899) (lf 14362001432) (lf 1269899) (lf 1269899)) (node (lf 1958063) (lf 126456320278586) (lf 1958063) (lf 1958063)) (node (lf 47834326425623) (lf 6051225687487578062860) (lf 47834326425623) (lf 47834326425623)) (lf 3309867)) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 15435874376) (lf 8120705081) (lf 8120705081)) (node (lf 14832738461) (lf 7969822184643240591382) (lf 14832738461) (lf 14832738461)) (lf 3457387)) (node (node (lf 121506572181645) (lf 8634058105779951190060) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182403) (lf 16443326538) (lf 125908377182403) (lf 125908377182403)) (lf 131407411962027) (lf 100064886702132)) (node (node (lf 819750800901554310) (lf 102266795671606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707800064226900869260) (lf 108862657576996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147479) (lf 16644137080))) (node (node (node (lf 112711552966797) (lf 7527046286976412385308) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 8633995066380284166208) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571270) (lf 7231871351402665394188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391803)) (node (node (lf 84023517438318590189256710) (lf 94562832252972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550758555) (lf 8486484170782192386124) (lf 12550758555) (lf 12550758555)) (node (lf 15772459235) (lf 7969822190140798730272) (lf 15772459235) (lf 15772459235)) (lf 3506553)) (node (node (lf 1302683) (lf 1116992771199516724) (lf 1302683) (lf 1302683)) (node (lf 963883583311200390) (lf 108861046964236) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906480301) (lf 1035927978913873974)) (node (node (lf 90068884532267569981440010) (lf 1026920777310076982) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 111062083518506) (lf 14966972619) (lf 14966972619)) (lf 1693419988264353848) (lf 11543085080)))) (node (node (node (node (lf 1597587) (lf 981884780365135896) (lf 1597587) (lf 1597587)) (node (lf 1351104630041640972) (lf 126456051843126) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134467) (lf 130855037943876) (lf 14430134467) (lf 14430134467)) (lf 3293453)) (node (node (lf 7600842271574581133446) (lf 8633895967397272535068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512781245968597014) (lf 9150611986836148224064) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 136354006221012) (lf 7305604288900155785236) (lf 136354006221012) (lf 136354006221012)) (lf 3375445)) (node (node (lf 10330573028833030774804) (lf 7896071249239915102252) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12953460897) (lf 9150639019429028773972) (lf 12953460897) (lf 12953460897)) (node (lf 15369543845) (lf 7969903257133114802212) (lf 15369543845) (lf 15369543845)) (lf 117657073008664)) (node (node (lf 2886000675) (lf 136347495497780) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 91269531746326) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941713) (lf 963882479772155980))) (node (node (node (lf 1105927) (lf 128649974579224) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 12482838586) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 6789068428839538032652) (lf 121510599237781) (lf 121510599237781)) (lf 3178785)) (node (node (lf 1812111379) (lf 1026906483658915868) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 1053958868151468104) (lf 35737953558553) (lf 35737953558553)) (node (lf 122610245001371) (lf 7674728321559367811092) (lf 122610245001371) (lf 122610245001371)) (lf 3424613)) (node (node (lf 1286173) (lf 9150503889449974857772) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 126459138850916) (lf 15235375299) (lf 15235375299)) (node (lf 1892581) (lf 8781478938181588418608) (lf 1892581) (lf 1892581)) (lf 10470121500)) (node (node (lf 125905692565667) (lf 1026940568519524404) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849541) (lf 96767761055776) (lf 121509793849541) (lf 121509793849541)) (lf 2023651) (lf 14362435670))) (node (node (node (lf 42334217805837) (lf 1117012562409111576) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 9150639005135377612858) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 7305604284502109274124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3375413)) (node (node (lf 46732801187861) (lf 9150548916650155622428) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1053967664244621384) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070935) (lf 6272613645666841002010) (lf 14967070935) (lf 14967070935)) (lf 3359091)) (node (node (lf 990878240020267148) (lf 136350985551916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1103483074781839396) (lf 125908377182341) (lf 125908377182341)) (lf 1071986469458493610) (lf 117657073008692)) (node (node (lf 8486322024707295297670) (lf 7822284278442500816950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 93469628776486) (lf 1695823) (lf 1695823)) (lf 7986667575) (lf 819740897712504856))) (node (node (node (lf 7527046286980976582794) (lf 8633850931400998748188) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 116561118134336) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 7231889365801174908940) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3350935)) (node (node (lf 118209782210711) (lf 11543150636) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953542815) (lf 128656551526476) (lf 12953542815) (lf 12953542815)) (node (lf 15504007363) (lf 6789149506826970382372) (lf 15504007363) (lf 15504007363)) (lf 3416479)) (node (node (lf 1826975) (lf 1116994970222805044) (lf 1826975) (lf 1826975)) (node (lf 8486466157489704943750) (lf 84672327663636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1648378493627121710) (lf 12483387450)) (node (node (lf 102815948431523) (lf 7896125297933001785398) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 111062486171696) (lf 16040845519) (lf 16040845519)) (lf 2007277) (lf 100059182432280))))) (node (node (node (node (node (lf 1138821) (lf 426008) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 116560447045686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432081) (lf 108863999754296) (lf 14027432081) (lf 14027432081)) (lf 2023647)) (node (node (lf 1302673) (lf 1026906483658752028) (lf 1302673) (lf 1302673)) (node (lf 11363446580124630417428) (lf 117660629778496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106603545) (lf 7453313345080875483148) (lf 48934106603545) (lf 48934106603545)) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 7527091331768779194412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1532087) (lf 117661971955796) (lf 1532087) (lf 1532087)) (node (lf 1876069) (lf 7969759141945038684196) (lf 1876069) (lf 1876069)) (lf 85771235328024)) (node (node (lf 10625612834976808796176) (lf 12885426228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1477229061188665412) (lf 101165002326036) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 1958119) (lf 12886040640))) (node (node (node (lf 2483134469) (lf 12482723864) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 9150639002936354357302) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 114362765934666) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 3288604689) (lf 8412553052910864777244) (lf 3288604689) (lf 3288604689)) (node (lf 16577405111) (lf 981896874993221704) (lf 16577405111) (lf 16577405111)) (node (lf 1558297154224275530) (lf 6789122476433113088020) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539285)) (node (node (lf 120407194837147) (lf 8633941012189639344172) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 126458199326806) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 7674728331454972461094) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 126452897726488)) (node (node (lf 11476983971) (lf 981901273039798324) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 111060741341206) (lf 44535388921925) (lf 44535388921925)) (lf 974947) (lf 1053954472319729740))) (node (node (node (lf 1368199) (lf 1117004865827602456) (lf 1368199) (lf 1368199)) (node (lf 1450159) (lf 112162668904506) (lf 1450159) (lf 1450159)) (node (lf 9002984002601856041108) (lf 5682272791614206427148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375401)) (node (node (lf 14161191059) (lf 9150503880653881835548) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 1053959967663112264) (lf 4362543157) (lf 4362543157)) (node (lf 990912328639266970) (lf 8191048005539336503318) (lf 990912328639266970) (lf 990912328639266970)) (lf 3408231)) (node (node (lf 1279039888305635348) (lf 8486457131592242069548) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 55530505183301) (lf 136355146301546) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 7674755362948341383224) (lf 1925227) (lf 1925227)) (lf 981879286095626284)) (node (node (lf 125355399856260) (lf 16643981364) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 114359947362336) (lf 114912724033677) (lf 114912724033677)) (lf 1728691) (lf 1053962168901124186))) (node (node (node (lf 95117487743109) (lf 1035953265466703896) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953460909) (lf 1035933474257174592) (lf 12953460909) (lf 12953460909)) (node (lf 135804653084887) (lf 6789122472035066576908) (lf 135804653084887) (lf 135804653084887)) (lf 3522869)) (node (node (lf 116558702747794) (lf 136349911810076) (lf 116558702747794) (lf 116558702747794)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 14967038111) (lf 6125057707475405668378) (lf 14967038111) (lf 14967038111)) (lf 3539315)) (node (node (lf 2080595991) (lf 918834384642424884) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 82472767504396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726093) (lf 136348502523956)) (node (node (lf 1333096279248781348) (lf 8486367065097252634678) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 6375989319) (lf 111061815083046) (lf 6375989319) (lf 6375989319)) (lf 2023655) (lf 1026906483658555416)))) (node (node (node (node (lf 1204359) (lf 136347495333912) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 8043744286519220420662) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107603027) (lf 122058139484216) (lf 6107603027) (lf 6107603027)) (lf 3195139)) (node (node (lf 1433739) (lf 7084369465202851627036) (lf 1433739) (lf 1433739)) (node (lf 31339772698647) (lf 8634058116775067467840) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 7969876222341210996748) (lf 66526426865737) (lf 66526426865737)) (lf 3375437)) (node (node (lf 31338296188951) (lf 9150404810258172526636) (lf 31338296188951) (lf 31338296188951)) (node (lf 1499295) (lf 126458065109076) (lf 1499295) (lf 1499295)) (node (lf 1603336999258325028) (lf 7969786163542802956324) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 100064886702104)) (node (node (lf 88521290514576) (lf 112155286896692) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410416455883) (lf 114359142055956) (lf 120410416455883) (lf 120410416455883)) (lf 16040943823) (lf 1116998269764829248))) (node (node (node (lf 10000375941) (lf 12885426200) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 105565599039546) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 118761215164496) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227927)) (node (node (lf 11879456909) (lf 8412580074508629049372) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1053954470104891464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350227) (lf 6272631656766815633428) (lf 122610379350227) (lf 122610379350227)) (lf 3440987)) (node (node (lf 120409073901723) (lf 11543314476) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624713411) (lf 9150611998930776129622) (lf 13624713411) (lf 13624713411)) (node (lf 15504007335) (lf 7453313361573549899818) (lf 15504007335) (lf 15504007335)) (lf 837755301926486044)) (node (node (lf 15235113123) (lf 1053958868151468084) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104516) (lf 90170288537626) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811059) (lf 14228185172))) (node (node (node (lf 352267) (lf 1035944469373550616) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 7231799293808627335180) (lf 52232775721031) (lf 52232775721031)) (lf 3195179)) (node (node (lf 12013756563) (lf 8412670146501176623132) (lf 12013756563) (lf 12013756563)) (node (lf 8120639541) (lf 1053962166686400584) (lf 8120639541) (lf 8120639541)) (node (lf 14832853149) (lf 6789140491931134230550) (lf 14832853149) (lf 14832853149)) (lf 3359083)) (node (node (lf 88521223348365) (lf 9150548925446248644652) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 16442900502) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630361895557480490) (lf 7969885260326791331908) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1053936880133685292)) (node (node (lf 6912532515) (lf 1117021358502264884) (lf 6912532515) (lf 6912532515)) (node (lf 130305886822541) (lf 96768029491236) (lf 130305886822541) (lf 130305886822541)) (lf 2007253) (lf 15436144742))) (node (node (node (lf 112711552868493) (lf 6715389547731715719196) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 112163071557696) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 6125057699778824273932) (lf 135804250415255) (lf 135804250415255)) (lf 3473719)) (node (node (lf 1237015) (lf 8634112140179386712092) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 8486466156383682871372) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 8191183115727181119514) (lf 7181475939) (lf 7181475939)) (lf 3424633)) (node (node (lf 1319071) (lf 12214255668) (lf 1319071) (lf 1319071)) (node (lf 98530627489893313900199942) (lf 93467883945996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941677) (lf 963870384875814966)) (node (node (lf 58827831877675) (lf 963870381587365942) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 96768432144426) (lf 14966989007) (lf 14966989007)) (lf 16577781943) (lf 94561490010136)))) (node (node (node (node (lf 1335435) (lf 918834384642424856) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 9150548930943806783542) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 114362363281476) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 1433759) (lf 7896026204447548293148) (lf 1433759) (lf 1433759)) (node (lf 11437512781245968695334) (lf 136352327729216) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 136903762043093) (lf 6125012668180596998164) (lf 136903762043093) (lf 136903762043093)) (lf 3539277)) (node (node (lf 48930482233365) (lf 9150422824656682041388) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187618644951072) (lf 9150611997831264501844) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 125909316706469) (lf 8781478931584518651940) (lf 125909316706469) (lf 125909316706469)) (lf 116557292929048)) (node (node (lf 105563922071696) (lf 589876) (lf 105563922071696) (lf 105563922071696)) (node (lf 129207314800843) (lf 84672461881366) (lf 129207314800843) (lf 129207314800843)) (lf 1958097) (lf 119856096297032))) (node (node (node (lf 13221666949) (lf 116553870278680) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 954865381221662778) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510330785989) (lf 5534689831825006821388) (lf 121510330785989) (lf 121510330785989)) (lf 3440925)) (node (node (lf 14027202705) (lf 963856087936204828) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813337) (lf 14227767368) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 6494019607249497178132) (lf 121510733373595) (lf 121510733373595)) (lf 3514795)) (node (node (lf 8043618172539944263818) (lf 1116987273641525292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161600707) (lf 128657491050586) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 7453313364872084783152) (lf 15503777959) (lf 15503777959)) (lf 963856091493089308)) (node (node (lf 6778363941) (lf 1035945568885194804) (lf 6778363941) (lf 6778363941)) (node (lf 114912724082885) (lf 118757591285786) (lf 114912724082885) (lf 114912724082885)) (lf 2007267) (lf 1117009265149542484))) (node (node (node (lf 1400971) (lf 1026938369496236056) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 6125012663782550487052) (lf 52232641372183) (lf 52232641372183)) (lf 3391789)) (node (node (lf 29139004497941) (lf 8043744272225569259548) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 15704342600) (lf 8120639513) (lf 8120639513)) (node (lf 995415378645057692) (lf 7674728322658879438870) (lf 995415378645057692) (lf 995415378645057692)) (lf 3285391)) (node (node (lf 720662262378037388) (lf 125355869110316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377247941) (lf 16443441240) (lf 125908377247941) (lf 125908377247941)) (lf 131407411765419) (lf 102263909990452)) (node (node (lf 1035923583015338118) (lf 9150422830154240180278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 111061680865316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147447) (lf 1035953267949748324))) (node (node (node (lf 6346382602072256233604) (lf 7822194192156302082076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 9150503900445091135552) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 7453232280287582666764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440955)) (node (node (lf 84023517546408279781031942) (lf 918828887084269612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 9150566957436944203852) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 8781478929385495396384) (lf 15369789635) (lf 15369789635)) (lf 3539321)) (node (node (lf 14966579355) (lf 102259413696564) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 111060070252556) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999) (lf 1116992772475125814)) (node (node (lf 96218878664867) (lf 1035927976699035702) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 101166881374256) (lf 16040714443) (lf 16040714443)) (lf 16712130745) (lf 1026915279751708696)))) (node (node (node (node (lf 1597603) (lf 12214255640) (lf 1597603) (lf 1597603)) (node (lf 1351106279510409228) (lf 128655075131446) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134419) (lf 111063962566726) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 1187857) (lf 9150404801462079504412) (lf 1187857) (lf 1187857)) (node (lf 12416639155) (lf 8634112159970596012096) (lf 12416639155) (lf 12416639155)) (node (lf 16644776150) (lf 7453178241490100633620) (lf 16644776150) (lf 16644776150)) (lf 3391829)) (node (node (lf 1269787) (lf 8043645201829859950636) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 119861129461846) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074083391570215076) (lf 8781623046772594769956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 119856096296984)) (node (node (lf 11208532131) (lf 13690830900) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478226456714) (lf 96767089967126) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1941681) (lf 981896878281670732))) (node (node (node (lf 188423) (lf 136347495497752) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1026922976333332538) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 7231790286609372577804) (lf 119311307415701) (lf 119311307415701)) (lf 3211553)) (node (node (lf 1812127763) (lf 1035913683047874588) (lf 1812127763) (lf 1812127763)) (node (lf 66524816023607) (lf 1117009263874179144) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 7674755343157132083220) (lf 120410684874907) (lf 120410684874907)) (lf 3457381)) (node (node (lf 18143888236565) (lf 7896161321232462676012) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 128658162139236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711999717) (lf 7453367412465659838520) (lf 16711999717) (lf 16711999717)) (lf 1026906486276390940)) (node (node (lf 125905692565637) (lf 1035947767908483124) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871749) (lf 101165807632416) (lf 130305886871749) (lf 130305886871749)) (lf 2023635) (lf 1035945571099918422))) (node (node (node (lf 80999653353768227677749252) (lf 15301640216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 954868679756546112) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 7453178237092054122508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391797)) (node (node (lf 117108525670547) (lf 119857237147676) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 1117018059967332424) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245099679) (lf 6789122479731647971354) (lf 122610245099679) (lf 122610245099679)) (lf 3391859)) (node (node (lf 990879889489035404) (lf 8486529189186280128556) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026937276964839618) (lf 1103500666968145956) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1062978719843958954) (lf 119856096297012)) (node (node (lf 3288653861) (lf 7896071254737473241142) (lf 3288653861) (lf 3288653861)) (node (lf 5436465223) (lf 96768163708966) (lf 5436465223) (lf 5436465223)) (lf 2040055) (lf 864776894657298456))) (node (node (node (lf 7527046286980775231620) (lf 9150359765465805717532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 8412670166292385923136) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 7453250294686092181516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408193)) (node (node (lf 819742003734659206) (lf 1035922479140732972) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581243) (lf 136353133035596) (lf 1581243) (lf 1581243)) (node (lf 15504007331) (lf 7231871364596804927524) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 1318945) (lf 105557948629044) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 87970862596116) (lf 44535120453701) (lf 44535120453701)) (lf 16040943847) (lf 1053944576715079738)) (node (node (lf 129204227498147) (lf 112162400469046) (lf 129204227498147) (lf 129204227498147)) (node (lf 1712209) (lf 114361021104176) (lf 1712209) (lf 1712209)) (lf 2007261) (lf 105557411659800))))))
set_option maxRecDepth 524288 in
private def p27712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe18d80ad0dfb05bc0ca46fb85060a5c37cc6690cb91bc611786028dcf03a4269815a8dcb146c30146e1816a102236dc0491b011b6626a8d8a8daf00d46c146c99aaa2a5a079c16301e5048e026812280c7012c03141f3809e07ca02fc04b00bd0dbe021836e86e3010c1b841d38082074a07bc03f01ed03d601f80f480c3012c0304065809601920fac04f03e91af637886e08d6f1bc4364466d8de219b2348c6f10d791a0637e86908caf1bf432b461f8df2187a333c6810ccd196e340865a8c9b1a04326463b8d0218ea358c6b70d611a9635b86a48d2b1adc34a468d8d6e1a3231cc6b70c711b5636d86d48d971b6c365468b8db61a2a35fc6db0d7d183e37f860e8d9f1bfc36746c58dfe1b1235ac6b50db11ace36b86b28c871b5c32140038df6000a341c6fb0d0516ce37385b28dc71b942d946dd8dc616ca307c6dd0b65000e30780029c8309342c08e3f85fe083a6f2c0bf007e379271dc1611c75372e2f18dca9b2f015c6cb4d89806a36226b4c0491ad10e6e02c839a80ff014c03f407b80a601ea0eac04703a90e7602c839c874301641d041dd808e07720ecc04703b1075e02381d683b7011c0ed420f80ae083a103c057040d082602b82088417015c1054d5f80ae357a106c057041911162e7844486ef01241bb40ff808a03fa082c0450209041e022810680f3014c03c407780a601da03ec05300f9040e022810282030114080451f8b9a147a225c5cf0895111e2e784468887173c22144498b9e11222fdc5cb0bf5356e02a8d5a826b015409a413380aa04ca09cc05502710de6024837886f701241bd437580920dd26bec3351af9355e0238d569c7b2e340a18b769bb301146ec4e3b809a02f409f81229c7314040104e37843a38d633186598db61962719c5710c0538c6022816d01fd32ae2ba823298d731ac0a0813f188531ae6358143195538be0568d6c86fb01241be4e0d8bf2127a31ace0d0c6938b60f18bfc81e702ec08480f29c57030c0104d6180ae3582312c3ef0b49020631280809c5302dc30dc3ef0139184600186110c35389e09e818c9c4b1b7c3634e23863e06521cfc059073d3886134809c9bdb02046f680f4874701641d146e9816208e2314c6290101184637486109c3f15041724e1d887e128230fc61f01011b7e37e86df0b65386e0d082389c3300d40714ddf800602046ef860e8cab1ad432a4de180ae378270bc04502f611a40804e15834208d2344c0c11ba919f633e86889b8b37147014e1383420702310c62101013846057826c9bd7067c6f54e0f8be60b826e8c0451ba107c602781f08cbf1bf432f46758dfa19d2706c6d70ca5382e2fc82e49be7195435a861c91e302bc114826c91a722c430688f090a3014c05782291be520363f5880d135e036444547eb8fd6035c06d88d28fd7214406e87ea9c13198c325c6db0c951ab637e86ac8ddf1bc437746278c4e020234fc6fd0d3d381e13982849c0b09cc1754e0384e60a0a700c1211bf5375602281791ba937ee1398dfa8c9f07cc0408ddf0c9d37fe0be809c8c8b1ba43224dfd807e02046f680f69bf70a0c6fccdbd05d519ce37f86729bef02d40ca465f8cbe0a0a30cc6fb0c3137d62858dd78b66375c35c4df3806201da6f8c6fb0c9d188e31180808d0f1ba43434def80b20fac04e462f8dd218ba6f6c62f0dd2188a315c6f90c5537ae1288047054607526f4c6d70c69379e0dc8b249bcb059c0794de384a20aba6f0c1a1041d377e37d86209bbb18f40c24dd387ba060c0408dd30c7904de02a81369bb7021c1364dd9818203fa6ebc6ff0db9072e02b81ca9af701646bd46d18dfa1b426eac2a501fd072e126820a8387070c00581ca82770154064813a9ba71be430f4dd182f203fa6e7c04704a2067c0eb4dcd801a007c0e0467180aa04ea309c6130ce136f66de86729b97173c24b85fa835306a40d585c89b3713546cd4dc980da0f6a6e3c121028d37163768dc38dfa197a22dc5d906da116a2f2c5e50b960b642fd4dc1834a00826dfc031038919a637f86689b7b1bfc32e4dbb881e10aa6dcc2711b6f074414b46e18dc216ca6dac4070b491a8637886a08d57033c2e446158c2a1aac253467b8d621adc33d4db38d3a36c637f86aa9b5f02cc1364dad8b6a180a6d5c4a91b5316cc35786f10dc1369e22d8da58d3a1aa637f86a89b4736742e44da1850a18de31b86618de21982131c26b04c602726cfc5950c05367600d801d0a09366e0c5806d02b536662db8d629b2f09341034d9589a215c41ab83d09b27120c6c8c40d0851363e004801d06c1068e0d181a105ed363617b8057034209341044d8b82de063a6c4c0c501c511f619a847c9b0f01641f983350745361606080e29b07038c00d81c68c631b5c3184d8186ee14d629685350b9135fe0488095004106960d181a50b9135f602483f306e935ee1fa83a29af317e42504d7787fa02726bac5bd0b8611e26b9c5e91655065e0b6818e8323065c04381909ae3172c2ef85fa9adf025c0c9447d80b20fcc1cd447788fa16fc23b4d6d82e2063a6b5c059065e0edc1f5839a9ad30fb41ba4d678aea35962dc8d6389aa180a6b0c24f0415357e0d382068d771bf435d4d5d871a12b26adc0d10269356620b84190041355e0d3824b03b93556543848914c9354e508848913e535460e882bb03cd) (q (ReplayFast.packedGroup 6 0x51402f4b558b9a071a359c4fb0ab1195620d84c08c7b05cc06481328c4315d41ec44bb8976356a068c17301fd018e0528029075a018a013c133026e0344260402397ea009c2d18022804f009c31080a9184d18865e28027013e3794011461f8a0638e226dc5050b9107d626881878b9e180a05ec05302b9020604b8194804f2f9c11f819d004e008c7348bb5178a02f45da85a30101046e26986028103058411f819d0082013c61386551812046c0878c29174e03040bc8e17020230ac22683e10c42187c0408df10c7a1acc0fa84db05a604840c3465586321a245d381111c1630a205ecbc502c22e3432a81150212302405e8ba691e317ac305485186720cdc2e446ff81661bf2114c3ed06ed009e0138be7004608a45bb80a510a108a64788b5504522f5c37f8e6a985b1af435784a691e32f1405488518b46309a32acb8d027e2f12318c5890c151876123826c87c7091c059831d04d9009e0138bf487bb0fe41be43cb802a03fa146c4410c0508b626a856d0c0617340e1422b8036038a0f9c59f0c05066e2a182e4831b05ec07f402797ce008c0138bb48247163c3054027847e013c0208027016602dc5e28c2702c2048c31386b50b320f2a091c3e30b3230b205ec6891cea2e3417380bd0245009e123823f033a013c020819b174e01140bc828d1812009c5e2816103c22f5c0c68b77028208ac0c1831304da08442cc85a303e630b46138df107c61882115c04f0c7a08b430f418d80a623c4428809d062604f46e94027833a08fc0cd8ba7051a30240bc8b55048e0c741ee863116ee009c5eb826d042208ac0f986030caa187471e81510319194e2b186028c632d5411481e117ad0f7618e81791c4d0a360bc83190d1239d45c682e703ea194c6f48e3b032a2f120cdc23f009e01040b3819b181235dc3188081045b16642d18c2d07c6309a0cdc247047e067418c822d16ee0a345e2814103350a3618c828c845b0c64123823f033a0a345e2822d0337066c737422d86320a345e2805302ce2d5411f819d009e0104736813f042208b45c681f3005e37c431083dd184e11b4301428d851a04f47314e6f9cde09b25fec56317f939d60bc824706320a941884e738ac639c62c0855c9bcb0c7437e428d82de0c74123823f033a059c05f812305ce0c441468de50c5a09b46f88e6f842207ca736c13d00ee2f14017813f171939ae0f08c089cd339a401145a18b42180a734c16f063a02cc0ca4e6781361022732c17d062108a60578851006208a40a981d300f5398e0b7818c9cc315bc11b4e5f85fa027272ec24702fa38a272ac56d1ac530560be8c149be70c8c1b74d238b0602720e9c56d0c05008e0e98d23004638b469b463f8c3218fa6c1c33106c935de1478de4855b0ab415585c8982b09546bb4bfd89ea157a328c5630abd074e5f380231ca903de1fc83748047008c5fe4027842e009a053c5150b91008e0e98be701ee008c5da406584e60ba2011cbf51b0619446f9865100460674053823d021204445bb8b8d185208540a0802903e6305432a843f0c3a03a4032801d074a0d82328c19d047a19426c1c23d033a360a72cc4d1088919463288b769be72ddc5d380250d122e326c1c0a716ee08540a0819b03e519460538141042a37ca07bcbb501ee2fd2327c40d1c9d074e0e98bfc88df14741b1801f038d08ee0d281c6845f167430141d397ea2f9c020819d03a602c40ef8bd716aa2ed401880f71b0608ec117846d816205541e480788477029c5da816117ae00c45aa823b009e2e343288117021230a45d382a502f23754082801b019a032c234846f08da17246158c1f0a2a0f9c32781c48ca308ec5da8b8d027e029c5eb80310162066c32881f28dcb150c0e14651842201dc03d83c902b1074e5f3819d00823964043809f015a077c5eb8b55176a309c5e2803103a62e34153806b02aa1b940e141d382c22d5409f81d3022e04246148ba7054a3754082801b003a033406584690bd21724305852b0a2a160428241d38476013c32881f304b6060c31e81d30c3d396e00f83629cb32f9c0ce80410476013c02981df17ae2ed4613803101ee058405583dd0c3e189c31e865503e6084412d8077027a061a327c2110c9d395e2e586029bbb187c6ee43dd87ba0f841ef83e31856307c616817d0092391a0cdc1610336194a328cdf10c42074e1f083e303a51916725831083a730ac3048c2c81ef2f9c72b8bc503c6077c0ce80410476013c72d8b5517ae30245bb80350636396434482a701460b6c17281f3174e04f414685f90ca237c432a8167017e30a431786450c3a188407b81d300be0f7422684530a4200a460f8c15065a0df272dc23b1cb207cc32a861d1c7a028c5bb4e59842a2dda72bcbc51b07360c72ac1e31811360e0ef831b015a05bc0c68b551b062f5a31ac01b00120702091c1230c6a07d2729c4d10c05394605681949c9f183c32e422f845e180a726c3110bd2392e12a860a8afb0c6c0ca43cb8afa30b2117c22f079601ea724c5e90c1538f65bb8e3d171a009402f4e4784aa0272321c51d06c90a9e36b8d8901c6145406385c9054e17dc170419b8c860612013c027033637ce02f8df303e539162b482349c8702d40c74d8b9b16180a198c333066217226c5c031045e0f3c03d4d8382a6180c018822f0ada01ea6c0c3cf0c05) (ReplayFast.packedGroup 6 0x1c8c274860b18a6172c2698d9e98a7113424d4c3789aa1e9a391c053002a001c02a872f099e30da22ec45d0ee60f2c02a872301e22e5c39e81210f8130ee0908cef198e0a3c67547d1991a314c1478c788f3f023c00b81d488bb1dcc02c80550e5e1e7c26284c709b2102c22e87b08f4f01640298019000e150c1b283d30b3a0f6222ec44d08ba1cf23cfc70b0bbe17ec240872f0ee6177413a80530032001c02b8601099a0d843cd874b0e7a1ec43d1834500ba10346328c7d03de1f422cac5950c151cce2ef849b0bf51c463b983cb0e161d2c3d3879f0e7a1cbc2e7879f0e22180c26887328e231cbc2b1856d0e211e9e385874b0f3e016402a8c3b0e7a1ec464c87d103de324c09087c1098e16e430180530032001c02b856b0ada1f341b387a3069a017463e473399321c463998c9b0e2207bc62b473380ae015439982c30f4e07bc6764c9b811e014c00b805500ba07546234c998ac639c261dc70b0e961e7c61d4c5780a6015c02e82c318f5311e62d8c47051e315a61dc6010e161cf461d84cd0f8204846498e710fa1324e02b805503de0b0c6764c3b8e160b0c39e87a300ba1ec402c80530032001c02b8c7b03de1f445fe87cd06ce0d34642479f8ee61e7c3d8877304ea175c02c80570e460b142498c3b0c02135426787a30f82103c63287d103de0e346974c6580b2015c5fe855f0f9a13ac1a68c3d8dc61a942144c3b80a600540038055186f03a40ae4bb78ad6180a3cfc05900ae173c39784d30f821c8c162879f17fa1f440f78d2f071a38cc3d1479f8ec2001c02b80170f9a07240dd8d0303de180c2b187d08ec7329c64d814118791d7e285875b8d7e198a3a0c05300ae099c76d473f84e2035c14246b584e20a12313c6b50c4d1cb602c805700aa1cb45fe874103de331464c810919b91cb63968211000e005c02a81c90e7e06ec64a8cd90212330a3abcca3028230e23aac14519811cce39981210f3d1ce60da81b70ec51cd60db8ed28e3f1ce43e381ef0e311c2e38582e08e33015c76a87190282050c65247199daa014c02b8c3b027e3192388ced10e811bd635286f50be91c2e385831b0dcd1c3e1c684a68e170f2c38587190e7a1c4438780d70ea91c4639787350e221c7c090805300aa2da40a2831b17591cd6397805501ae1d5c3af81210e6a03c4086875d092e2eda39ac055172d1c6639e870b0e5e0ac43b987191bf21c42397c05900aa132c66d47198ee61c2c00a800701c6020c1e5808d00a6015438c80f1031e2dfc08887bd092e2e42385c70b0e5e1dca38cc31b186d1c2e39a875b0e16037438c475b81b2035c3ad47358e0e1cb406d87348e5f1ec400a800701c60ac41e58c930e5e1c1c3968275050a1994352831b16fe2dec07881110e6e10ac2078ecf0e71324e3be8015000e038c02a8ee90f8204845be4c37992230dc0a08c929bf309d4385871f050a04846fc445d8e4611743de4ee984ea0ac43918761050a19943528ecf0f7a36962068487085511762ee80f1090e036422e8da508553b9e0da81ef1a0b0e346824d35869a07bc1c68d349dcb13bc0f78ee3871a153a770c42b1dbf0a1476ec6670d4d1b9e0298015000e0154373815699b7105426343cb811a0f2a295c52b0b91325e029805519b6325c0a28c5696ab014c0038057002e180c5aa82369db715bc11a4ed983de0bbc2a686798daa19e276bc1b71d053b56029805700aa316466e814519313b4e277850a9da304843e34ecf80b20154766c41b09ba1322738c05900ae39c2765c05300aa337c62d814519353b2614286f905313b1e2f185fa98c3051409f8c609d8b16042d24ec38496069c0eb4ec1806601ea75fc3f90db53af633982e89d7706b40d785c89d7317240d782f6817f067c0eb403f817e00fa75bc39d0746133473f4eb582f20aac07f4eb382ea0bd40994eb1816605bc04e4171816605c404e4eaf87f60dea756c24304423aae0d082069d5305bc123831d06213a660228e989d4f106c34c4ea589de143a751c0391b053a866f6809d00aa0bda61fc3a9074e30fa74fc6a10da53a7616d85fa9d3715842b3839a9d33012423b429d87f6182a14ac2950b560a7229cc4650672182c29c83769d2f00d40744e95848e0c426f6c057049a027201fc03f1bd93a4e13285751d2301bc11a4e8f82e603240834e8d88ca3a2e1fc837a9cf70fcc73d4e8982ea0bd412683109d0f0bd46cb4153846608d40a986f09d0b135403a815e9d0713b42854e818d76142a6fac4ed1be939fe20d84c281db030c09940e781da00240734e7d882a110a73dc33506ed39e62848e778d221b4a347c5690c050da634783b286bf0d7c00683689ceb02c403d4e6f8cce0a0a736c4cb082a1112735c5af0a1139a634f86bb0a1216b42144e63882a112271ec12d02b938ee2f8847e9c73104c2234e2788261112712c3570a3d38866de8e069c2f080417b4e0b89ea15626f4c4cd072a13026f2c4cf0d311a3e367868e8d3304b426146838d061a626e9c4f909ee00826bbc415098130ae1308e20985303740a44c278402156a5fac2670b492ed613982ee974f13bc2a74b8d8ade180a256c40f09592dde02980ad013918fe26684c683073894293405f830618fc02f4685806601e2315c035038d186e30c86848c2f05c405a861a81e7009401f80a116ee03cc315861696ef))) (q (q (ReplayFast.packedGroup 6 0x17b46634d339b860a2a697c4d11c4d33860498085032931a61dc822e878b0f141174643802600143214c5d98ba33840a18c6898bb051409f8c5c9a4f024c042857c998717345db4ca58a32180a63cc6030ada0d8a5bec3cd0c052dae1ca8558807f059c01f4b698bd2331a3dfc7010876061a3c9c1b91c051c9638d8b7f16ca05045be471b8e362dac0a18bac8e37051409f8b688e2706ec288470d8c061c0600980050ada14641b143c1809601443808b7307823022384c093010a1efc66187090bf21e643868713092e0654392837f180a10fc3b685410e351c962fc8c788e2b10ec30147138092301c009800506fe34cc602470d8e261c2666185f90e1a330c024800500221c5424b85410a861c6c3928709038e06e45ea472789da142222dc40d08b51c5e13383208e2b1c3438a870d0092011c00980050e2e15042a1872706ca1c941a48c0518262f8c0f1852317f2166460e470d86021c323bac045180a042c5d1477180921dbe5c5837f17111db60228ca48e1b330c3b885f90f7e012402380450e1a2f945f08b9d02162e0c21f8be306fe349a386ccc30ee2125c386876d1a5e1e4a386ccc30ee2125c2fc80490ede34bc2a0877506da1c346034d2f81e234ba3b7c5410edd34be66185f9008a0b045d04771998617e40228013000a34bc2a183650ee21e643d787cb069230141478ba29a5f330c2fc8d2e9a67150c1b24d2f808e0114007800517c22e7408580e91705349e160876c9a2315cc3014cdb81b610ba661c79919861efc0238005002235c42ef8cdb17d6150c0e38bdb03be0c646004cdb8092004c0028c2306fe306468885410a86336c38d4d11812602140ca8bc90092308c0228bab001e00140848b9101d234443dd836d0a821f3a661c5df198534462f18cc69a070e0c5f24cff8f32120c3dd4cef9c9e0a0a676c1b919b933ae0ef8c0099bb11747414cdb998e0d9263acb9f021a2e123dfc5df18ea011c3df8beb001e00146688cc701d21c840238045173a011c0868b8299af09c40dc84ed1d06176c6eb47bf98ea177c3df8cc39986331c668c7210f76122c3cc4cc780920114209847a99871c843d784910f311efe63a8005002230bc2d18c0103be315c5ed476f8f7e07443b74ca5994a330c662cb87021e2dea661c045022a33060848ba0994b01145cc8b7f02162efa36cc085012a102436c822e9937133c096815898eb17e463a4c978c06134c26a83609927133c3014c9181b6381c33286a51b49323676e8e0698fb15d40e24c798092301a38dc7270e2a0db438d4c758ea6302c00280110a86071c2d18c7517a2077c5fb4c75808e2f82632c4d5045d1d4e38983010e1b1c3416082b50e111c3638682cd0ea51c4e38982d3059a1d62389c709058e1c4a62bc543038d314e2e185c703613146267815e989f0c8c1c0836e988f03a40718c3b89a6110a61bc00d0026006400f8d59088d233e6bf8376909b0fec1bb47d789f615823e8c099011606523e3c3c10f8b0cbc1cd47c3835207523e0c41d0c4f0cf42e4457b8c4e15ea3dec35d006a147a3dcc5c90f6b0fdc2a9833d07391ece36a854a8f5b1b3c32e47a78cce1bdc2fa47a58f4a1e9c3f380db119d1e9e06b80dd10991e96404888701b226aa3d1c275024236aa3cfc4ef09e22c023cec5870f2b179c305476588261d762f885c88eab0d2421786a30d4e1afc333850f0b5e0a1a3a7c3490e9b13bc28445a98b5216ac77047478836130473d847e8e8b0d1c284473d82de37b239cc15b02b200bc03d473789da14241d787338d2a1b02396c5f108e91cae33086911cd60a12394c4ef1cf2152a38fc6b90d9e152a38cc57500ea08d2388c03300fd165627784a58a16117673786c287971d04011c0230ef90d9e26885cf03a5008e38887d50ee61c2c1e580910106014c00c80070f3e117401184a50b2a1c647638ecf090230dc20483610f621e6c3e087a3081e0d1421483670d3a36c425383a918a2349c1478d408e3b3444668828f19fd1c661e5870b0ee61e7c22e8023094a16543994707899e056a2cac091011a014c02b80550e5e134c6e5815b0e8a13a43e8871d0eba0adc6998215063a34ea252c02308ba1c2c3cf8773079612943978dcb0e0e1cda252c73d08ba1c2c3cf8773079602340418015000e12940c780e50e52048464c85948e0f024404680550f7213a461d44a58e161e7c1e580530032001c76787450f5a1e54252879d00ba0d141b08366894b13343d34367989e32141478c74804711740118ecf0f79008e22e87730e160f2c1b387190f821e7c02c805500ae008c0468083002a001c252871f031e0394394872b0e5a1c1a394c05500a6311c64b8ecb051e1d5464847198e321c7e6e587bc8e331d2c0f7808d01060054003818f01ca1c6439e4595811a020c00a80070e8e1ee46e5818f01ca1c7a1b3cc990b2a1354269870b0bbe17ec26c879f0ee60f2c04880590032001c02b801700aa150c2a081c506ee182c2bb85990642054424d847f08160d9c3a787b50e521f1c01187650e72129406d8c9486cf0064003836704ea1f0c3a687c50f651d3602c80570f8a1d343d28d350fad1f1613a85db09e2314a3e1c7c30f8a13bc2ed8c5383a2060a2cac5df09b2172c2ca860298a3314c62883a7189d314e1d483ab19ad117622e844d0e16024404685df0bf6) (ReplayFast.packedGroup 6 0x940018047010a2d3c5ce8b990db233843a4831f173e06741b8408582fe00ac001800101aa02540428045002600140c28b67028a0c94204874906c21cec21d815e864b00040158045030a2d9c0a2817f01aa1cec26a815e830b00ac0228b4f00060c943a4818503e62e7c6c08045008e2e74009800506c614741b8c1df17350c960228b4f012a021402784088333173c2e584a081271344224402b833200ac0008025064a04242fc849f01aa025404980850bf21284209844909a613440c784090c510c960cc802b004a00041928d7901aa024c042800f000a104c22484d309a2132c0c78705026a01e438d43258e12127a173c40f0851066601580250f7e35e2050c1c10a3d017e0a280a100bd018621285c8807b3344009800500c22da41b0402b800200f401540619a5e1c243d7848f0fa500f6086872080571c845ab8003000204245e4802b18320dfc36c8c2e805700040848bc916ae024c0428013000a063c3808c96804b0004390802500560434606402b808a2e82012c045174200945a8800101aa1c843b680030eea0dfc36c8c0a804b011c5f08b5105ce302c1928bd1033200940098005007a0d841b1843b0a3200aa01ec72100020e941e080bb01aa1db40018093010a00f40c7813d09aa00ac1e783bf16e630240528061064e1842192c005002614741b186430876004463e802b96a2180a012c00116a20214012802d00562dcc6028bd1030a362a173c3c50af906160098005079a0612149c3bd0c050a462a1849883e314740e3419d8526004c00286430a3a10ec63c418588760d8207ac4cd07ad013e1e4822e800701240228ba50002301c1488d271786058c05d810901ea18bc320862d000630840548185027a05145ba8049010a001403b8211009e0f9c5f9404f815201240228ba502c602ec08480f50c5e19043168df1008e2f94049800f047e06740f882e7030a04cc09f8bb2800701245e18095010a10240278003004a00b45ba83c71825000e1d28619009201145d280bb008e2f9401e837116ea0f1c60983bb07ce307c5f9832500050f9e042800500ee011c0248be507ce088c5ea845983be2fea1b8c14506e10f9e0428005044e01da027c04916a63192001c04f033a000a1b8c0a100c10a460248291180d0cae2e18448852311340248cd11c1a308a000c32b08b2188c0008095010a10242fc82910942127c025c4d108261122000c62308b200040248047008a00f40028b51170e301c5f08ba1180a0f9c0b484570646165c2d18c1117ee148c1b8867d00962dcc236822e8c47116402486230e07301c602837f1815188e22c86230e0518a602480a397822f1c1bf8bc28097012c11e80a30c511d260228ba30e1b0dfc5d447038ee22e3a311c32b000217e426c8049008a1284311849e85230a442fc8df88c4710d42f4847e8afb025404284088a570f346c0445988b20a4c1958013000a35e421d8cc318f1116614984590e19119e353866705151166195843b1b562e1a227c5c70b8211fa195c00109b23a642be8467065602540428e6f08110cae23380010a560cac26c8e9908b233fc1c1844f07021eac2208c1688cf0004023801108ce188c295832b0e0630046178beb06fe306469a81df17b51c0e26c8e9919a1188e3118291045d188e00084d91d3215f66688b9088cf119c2d1852b80923b445c54467852207ca22cc4d91d3201145d584570f750cae26c8e99009201146118ba508a21eea194c75b0a210a4e00980050b9e17341b24291801e00142e780e881cb0394120c5cd0ae2358a000c70905221f3c1208481052600040238e1d0942173c21e832906fe0cac1178be886570dfc2918c3086531c243e78e711836148c3048c1c8523090438480011c3a000412087090942173c21e8291002214f43e5862b17a606dc5c68748852309043848001094210f42e7853d08cd090619482930e121f4c022829118662eac19582410f9e331c3dd84590c0e17d402480470dda1aec76585870a7509061b68240865702540428d3b183213441bf8409185d0ca66d5800085271c243e9804905261ebc2478c230e121282149c001065210f42e782930092304c19584678f960d1c0e987a0865710f42e78bb686530124194429380020124149843f06530a4461142938e121f4c02487af091e387461142918e121f4c244824196d21eea000c00100922e2a000c70905262e4c0008721092a1f4a000c44d172211842338b91008e2e0c0228b7b170e00f438187d31ca62e3c3b883df04820ca41488b95000214842cc8b85008e2e0c2a281df0a3a2e02000c70300021f3a194c093010a02a40558b7f1c462e12120c04516f6024c04281630afa2dfa000c241008e2e0c0228b7b169a00f41488001172a09bc29542938e12334424f8b908483011c5c18241047a2e542cc8b848003188c343837100020cac1948dfd05263b52148c5230482188c343837100020cac1948dfd05260a4476ac5f50c1e1baa768cb9107062e3a765c34109d6144c28487ca9ca7025404284090b3a2d3472984a09cf3198c32581e8986330c46178597186930c638484a1087a173c1178d9f186137e66fc84a09ce3011c5f58e1d17c539be2688daa9cd7170c2de847a9bf310f41174dab801e00140744d3b812a024c2218413082a13a46198381183534d628e862a998f)) (q (ReplayFast.packedGroup 6 0x28619e832f01410bee1b0851e808b00c403c401380b2011417d84b51752395c25b82f704fa30c4668839d002600346158c57046530c60438099073a003403c8c57046d2ea63c6878305f60e2c18382ff1c822ea460dc8e7115b18344564ba98f3a03743df87d313d22a8413885db03a20ad45a9c2970df21ad23e9c0dd168a288427885db04e20acc35a86630cba1b54307854b081a15dc6b9860a8f7f037430689e3152609c42eb8b7509e2198c32e86d50c1e152c20685771c922a1a3dcc6c10d86199c35282890f1f16c4216472b8d4a10ba25ac0450e5612d43c6c2ff169d1cae02284b50e561e0e17f87888e571cac29e82fb07160bfc0f68e41060e1e3447380dd0f1e2d1451084f104e20acc3c1854e8f1f2a844f484f10a9e1b4c33082b50d691e363068a93115a278c27880dd16ea1eb42a7472b83da011417d838b060e0bfc3958789969a2d1a395ce410e561e1406e88e68f0b2a5c5108b4104e20acc5d387838f5a0a12395c60d1c822a4445689e314de2e9c1a680dd05721cac369476b8d2214223b3c3eb18351d66211813109851cc61f5839c896b172c2ef8e570c160bc425a87b88e430d346c844bf866a0fcc1ce42fb899e01260968ba8808b1334007873b000b003c002809518620164184830b060e39c404584050c62334473b85c10bd2064c00482f71d1e0b743df849918f218345898b5310c9001600784cd0c06173417d85b50e4204bc25f811f1cae0e3c02c8309060e39c40228049000a11fc02d87590e6218343e947318f121e3c398878d0ed61e0c3c284ef185209c42eb840d0c721b8a3acc7590c1a1d9a73bc30b1cee04d474cc6310b820bda748c485165130c61338233046a30c41e186f1074616ec00e82f7002305d409a4005800a00440e382369cef30ac738825584aa169217dc4cd071e016430182671d2616e41198235098601cc09782fb013a00440e34e7198563a4404e4c7d810e31f272fc5e90b91394e0c0885e9c570e8c1f583da9b5701642218445065e38aa63ec135011600741d143b98da61a443a6400f801e36ac72983b918fa2d3a729c3b91ca607b41c58c7d0f3a397c2e885e90bd639be737860d13c62a1c54a8a9304e210342788c049cdf2d1c59c8b451442103c2788271180936a61388da89cbf07e404a863107460bc4185833b067a0cbc2e48ea10bfe01bc20383da9ca731f4720c9c71c4718344c34e1d803a383600680e89c1700340e34095802602526fec41d0041025604a83a29bf30cf41d14df1816a056a6dec5e308e936ce35286c09b573634126820f003e0e8c04c840517ea02126c6c3f7049e36326d2c5e70a753636107801f0745362e2478ad6819305cc06481349b031bb46e1869f050a16c42154d5f9d3e10aa3e0c7c10745119e1638467085534ee19d801d0b96178c23f87c104ee03fa63ec5cb0bbe182c1fb83a306760cf463e4d27890626d267fc02104fe338620f85c899a3177c3184cc7881e12b46d98428992f36b43184c7d8bbe0bc42e44c79893e1b2636483c1105d0ee60fe81f900b2099c61883a300260cbc63c8c7d077239042d24c7d87b6101c72f4c7984ce30c402c806f1cbd30c62028c1b87ee1692007cc1b001d307e1328238983701d41c78059183e30c42668c1a9863049c6188c65849a083a5dacbb5189f36f47014c31802206846158238983f13340968c1b9ace130a602c6bd0da6153a5f9c1a10a3d2ece1a48d92801f003c2668ba989862e562dc860297270acc35a4b7585721ad25b4c1bf0a3d2d9e35e86d296a70d3c1e04b4f9626183453e4b4d8c1a2a521a7c34f1072120c42a48f181b603743f2487b9cee142a3e5c467085d003e17a87cb001d1f3e0d3824b041d1f2e0448087041e006c09947bf818603aa007c38f00b209347598175001e02723ddc5cd0c0514e623585388e6f0d1c39b43c58baa0f12015c56900551d962e787648f5f091c758467d899619f23d5c4cf1d4d034606480d08f43159470540298a5e00a225dc17709751dc61258d5e8e0b15bc2b1856d0e0a1dc4045807d00f61d2400683a08ee315bc2b1856d0e0a0e7c1ce8749001a01fa382c7050ee201ea3bac39f073a105419784488d330e7c1ce801f06761a64106477180160034104809b07391db6300860b0b7e0bd426147498c021cee09687218986171c17b47098e1201ec03f808b0cfa0e7a384c00d005e398c1d047058112022c104801f07391c061fe824f01391b6612682088d0706ec10e467d825a0672321c19f03a9190606d8da48c5f06e42854245848a076a316c1b70c5307a474186238d76192230cc01b0012071a308c0c1001200742bec3651a5e0d8a27fc19f03b111b674d855a88bf02c403e44018bd2106c26e847487cf137473f43d7806a03aa1e7c34d1d490f16242840d08bd0f0660683bf9756042c5c8434f869e2e8408cc11916f50d3e0898111177d0c9617b82211b190c8e4cc8ab901ba22f20e2c1a10389067620a84c2830b13fc01040a58a622132042c8f10621011e023886d037221ea023c1b5036e221a01ec0c1054203fa015c201046500a62de85b70b8606a412281d6804b00cc03b4003870a0eb405283df0646000c62786870d361002001c385075a00a40528487069e1a0c20040018002000c0158025008a03545d58381007a2e8a012c0450056) (ReplayFast.packedGroup 6 0x375c75248d381b610aa457c4f917e522ae06a8288800b1354002489f80720d92445c34d1cd11e161a6876d92be1a8c214400f800a003c38c476b814212d41d1473b8116026c136463b83721eea2fec0ad00ed004e00985fd0c0215bc2b5856d0c760c1c49282ff0f3a193c3828b1b141a252c58b88ab15091c16306891b14fe2a044ee8699837609c415c8cdc8c9f26c430689828c77004c2b6856b0ade18042fe838b0f3a249417f86990c9e1c144698b4d160a2d2c31d89628e0b1dac445464f802615bc2b686990c020bfc2fe8925060e15ac327891d0e0a1cec47688c7113e22cc0dd83cf0e931d6c3cf473b8c1a1cec45746998c021d2434c83f70ed91c16183856b0e0a15bc300838b135e21fc3a4812d02ba07b406a8784935f15bc4d1c60d1241247630082ff0bfa15b44928e408c9f004c300830b05fe17f42b68925060e1e7425f87590ad615bc1c5891d0c9e268c4d7863b15fd26be3e98a9c9347037430689a309de18ec4e4464f81ba193c4b0893d121e24a41a68c291725193e306864f083617a44d5c0ff08fd24762b6856b0ade247476889a51d96272a48ec91d120524962ef8cd10c160e743da833b09860bcc2e4491d85fe3b42475c1ed174d22c676f842e8f7703743dc8ea48e57036c03fc72b0d8101261a68508802701fc26687bb00fe133445882ff009229dc2bb8013071623ac53f8a8310f6246a475c07f11620124183879d002623ac4a48b15163222ac50549058cc623be35f8ed691d7133453b85771cae0e2c475887b0c1a2c5a43dc4ef037621ea475c60d129522c6024807f099a29dc2bb879d00260e2c47c89af135a13c42a586d30d2222c43dd89aa91631e7476b89ac809301fc26687bb0091227613880dd09e2176c2a586d30cc21af45ba840d1511221e4f489e713be13c420684851691193e06e8929124a241448e8b750bae13c4138864e8f6713c44f2404980fe133402482ff060e1e7400987b3110e222c43e88eb116223bc455889c910f133453b857700920bfc1c58887140213bc2a586d30d222a6c3a7887294030124457860d1cae23b2443c79d0716221c4368a0111111ece03f82ff00260e2c53a87b3187131e633186bf1d0530e62668e570f112ea62ed82711c9e2e4a3d9c4cd14ee15dc1838e570f652d9e5b3854a9693357c2a54a2584e227962ed860e8f6703743ce8a250f6613bc2a586d30cc21a444f28929175227a24f2c0dd16ea2a6c48247b3953a2a644f284f10f662dd2512c0dd0f3a183451284ef0a961b4c33086911726243c54dc1bb1da528965a48c79144a13c43d986b494ef36b43054a75899a395c4b94a71871623f44e089c3140313bc2a586d30d223b5a4b9c2ff1c81249e2e98972923309c414149098eb60a2a480c48f1175231651086dd12b9190676f864090f721ec2a548718302201a34bc5df0c1501fe00982ff08ba01fc183879d0d2e21c44a48b1914162c5454188ab837613b4447c75f0f3d21c617f830710e229fc48d89dd03761c7e138871f0cc621d615a828290e30c1c586894303761c7c3318a070f3f09c415982828e3f13bc73846dd84e20acc0dd82828d2f004c17f845d00fe26a222ec0a11d3d01fe009869705fe0c1c3ce807f12021b74462887d11de227447588b1069a06ec27682710566117428746dd8d2e0bfc183838b111e1b7445788b310e222ac27785df0376182c1e785770e3d1b761c5830705fe1a5c447890909de21d43cf834d01b6257c3ed81bb079e1ae4367854b0aee182c2e885df0bd2227c46e8271081a1b72484c69711c121d627788751126231c0dd82710566177c7758282911f183445788710e7722ac39d888e9203221434bc4cf0d2e325c34c407f85fe1e74009838b120201fc4848a75124e2a6c54f834d03760174276873387661ccc287490987160c1c06e8b3f15fa0d344ad805d07661a4c50f8661172518ee1a6805d0c7501fe009890101ba0bfc18384bf07163bb403f879f12120d344af86630d4610bc21684810b621034200828903762472484c4ef14ee276c48c85df04e206ec30582890aee1ece3d986628f3f0c1c25f879f069a257c33186a3085e10b424085b1081a10041428289056606ec484495f8d7e1d323cfc4ef05fe0e2c49c81bb15fe172c25a85df073a182c19d833d0aee17242a5826f0da61984144407f87161e7418382ff0026240406e8eed0f3e257c02e813d096a0e7400f801d001a072403f80eb036a30e24afc96112be29c42ef84f11dd51e7e3cf8b031402177c775ceeb0cc529c64868b93124528065008b9314e13bb63ce87be98531d6c3a649c993b624645ba81bb0ebd268e06e89e5124629c454c82710bae2dd402e84f10cba19943078639185124063ce838b1dda1dae4d18901139227341a6805d09da1daa776c38b1382267c1a688fd00ba3ac2775c6d51dd3182c2bb854a9da318344c0898911e63b2e02e834d1d630ecc753c7330e993a7e25a839c9d3715dc2d24e77806201fa39dc1bb04e20ae422e83ce8d4309c415c82828d2f133c39d46278676189a31dc0dd07661a4c34b86a10c7610b4614cc290816047c2614e718d7e142a56dc54115b531e651282b31539315e2428b248143007c00680a0896b026c04584b4986301741d9476b87661dac3494ba9837609c414444b78b7e130a25ac26d0ecd)))) (q (q (q (ReplayFast.packedGroup 6 0xecc10b854e894f2bfc1c6869d1b62129c26c879d0f662d1237ac6f5159228644a8848f04e2175c15c8b758bea1bb46e187048deb18345ba8bf30bae0ae45a5860d0dea0d1417f8a648deb1bd41734bf385fe278a5bac2ff14dd2a8618388871626281c55b82710bae0ae455086ed0bea2d9e24a884a9543370c5508282969b05640ae80ad00f50d86005801f06c11eae26e87aa962b2c544324b4b891e2d262498838857f261c15f896e9633175c2e98a08962b124456c4b0584e2175c14b4aa1836a250a54ec0e914012a6e59c840f16252a164e38a83932e123c4d44a81940e123c4f94a7f94f61ff43ff82bf101d29e65408a7f14f12a065838b1309122ada53fc485091e2b0a53dc2cb124929e656c8483165529de1cf8a7587ea0fdc34b4a71893e110a505c807091a26d2500c9ab02de05624f3c4131cbd2796041808d032a1b9a4efc9df091a125456149df9072122442a49dd811613a24e4c27d04fe008205ec055017926be27c81b093570564728815c930738ac1ec493f856a207c16489e2924b28841598a96923b17542eb8a109213026c27448ef865e0e72467c2b905a2207a443c4d319851c160da82828caf13e427988ce896b104c24b844285970ae416589e2864b06940e042df8ae2147a104c41305bd052e32b86ec800b0014443820905fe052a002c0050996173c19284b48c5f15b472b44b585fe1e24104c209000a12d41b38704896b082400285cf09960c960e9892485bf125c6de420985fe390425a8887074200741cf8099060e18c42f4810705fe1704104800d003e00142e7862f09a6180c2b7856b05be07245a08a9712ba28844328d7305660c92462c8c5152d18be1d0839f065e0cf400e83f707d602641c5813511de15bc17b85a503da088428f8b4109de18bc5d348ef803e19b2457c3470e3922762d782888db3007400680e2841308244b9466d8db20bda104c2ff096a00141048887073e0e8400f801d001a0c1c04c86310bd2041c45684d3192e15bc2b582df039218344af89e3105e2a1c49082b9064b03c40dd8cce841312d41c5813d0412221c1cf83a10132007409a879d060e18c42e085d105ee07b45d3860d0da62a4c4f1866d04e20ae46db4209827a12d4443839f0742026400e833d065e04d4104856f0c621d9c2e083250a3e257a104c8870742007409e839f013204d400f809b04123a62443c367000921ee2448b24896b0bfc25a476b8cc21a44144876b0a1d1d6613880d7056e36840a44709899610542218e6d065e1a6601b836288bb15ac22e44b5800a12d42b58186896b001425a86991c82221c38484cb12ba15b41c58a770aee21ea384c0050cfa1a644738699152e001420a84cb0cfa1d6444384ef096a1a64720838b12ba2bfc0dd805d0e660d0438484490322219407181810142318a443c69916811f4e2f685c88f7f24247524699896a3904306895f0f3a0c1c4908a930d32278a3b5c34101aa1122311c75f051512d62b78005030f132c0c340a189961054023c039006a1122002c047000a2c42007c56b01410016007854305fe0012009c62303cd0016002876b008e004c3ce838b096a15dc58784f10a961b4c34886b0896b15b425a891c800b1dac2b6800f0b960014301476b801e004c382ccd1073d1ac65868ed71285003e17f800e88a322bc104414d882224fa04ac56f17e9003e0238013012a1e74183876b150a2a044ee82b909e209c4358814d001e1142358c047060e2774138879d150213c415c801308a2003c38244518bae29ec1c5839f0c6217a453c84110dc616cc30786b10c261bac253829908a217d23b5c0470c9d1d260dd86c98e923b4a327c60d16250256327804780260bfc04a8047029a003c0a5c39f19a21e22023c09505fe0c1c3ce80130296172c2ef8cd107460e7c19d833d0ada003c6b185c904de271459f8a95008e198c5a188ef12b50d3e1388cee82971e0c04ac013012a0bfc0a6800f073e33440a5414d8ad61daa0a5c09505fe15ac2e6830700260e2c1cf83a1013218c43b3801d001a0cf419786030b8217a428f84d7020e0b7424c832501d2047c0a586c90c1a2bfc59c8ad9069e0d146634095860e1e740098d870716053400780950b96177c668860b06160e8c2bb833b067a17241378d3b0f7e1f4c277854b0c5f1b4c348862e808f221c023879f1131221e06e82c705091f4e50d8b3d16662c942ee84f1081e2d9a3dfc5df0c1615dc3ce8a70812b004c1838d87012a17a4318830b0746007419d89aa812b25cc009814d001e0bfc183879d012a0e2c4d783a3123a0cbc2bb858b13061efc47380dd0fa6221c44e8aa08f7f1efc45649af8ada12d24c1c56d1ac616ec1858ea1080e12b248ec3a3003e15b404a80590c160c2418585c10b6a082404e8d6318fa0bda256c4d51b91003e2b68013012a0164002800f0616325c615414d860e004c1c5839f0742026c3188cd1003e17042e885e905fe39040a6856f04120bdc08f898309de24744d78b391442103c6d484ac935f18342428a86923b247457f834d198e2ce248ec60d1516247453749839682257e3068a90923b0d34663414d80260e7c66882ff1c820e8400f800d07161d9c18386310bd20bfc2e885b50b823344045809b0f3a09b430184d7038e053411b81ed1cdd05360a6822305ed246e0ea853a91db) (ReplayFast.packedGroup 6 0x1c4e1a687128e67036c3aa43af868e3a9c1d7471d9cd2087a389c3491561129e2088e4e829b103c0a6427d89a61112104c27d094e082437acb4105fe257a36ec2cf12e20b14404466d834236fa27ec5b10e0909f6104827d0f0512ae3fa8495125d0d3e38e828284fb0d3c17f86dd04fa268a1a7c209138e257417f827c8533098c190427d84fa09bc0dd8277041229ec2ca427d85fe08243c482990cda1b7426985cf041213bc13e860d12422a2c72a81bb1b520e341a784130bd20c1c7378a7b09550d3e3068a8b060e2a1c208834e84fb13bc14c866d0dba134c2e7820912ba06ec59c8e5515fe0e3413e84130bd20c1c73789250957047c255427d967213bc5958307082209f20c2c5ed0b9213f40c246dd841225ca357c351089112ae36486af0da62a6c25546d589b21bd2364c6910cc20a2c14180d50b5e3a7c22446ad81e2332233eca7b14fe0b4c4c6466d825a173c20a867d0c0e39ba320c56d07b50a6617f8299094e257c14c84a704122d0214cc2ff0c82268c336864105321eac10487890c1a39042778a8b0376103c183834f93c629ec2eb834e8cdb0bfc1048b4e8c8308245a3895d05fe0c1c54b8a210e92271a287c4e50c150ee61dc8e9885330bfc1048789169e3904277830714f60a64306891d12422a1c4f181bb081a0d3a14ccb2b081a09f65108ee91189082617f84a7060e394414c820904fa129c7288af9167e0a643d58b33071a2b4c53b8957161a0d7c1a289c1038606d468c43cf81b61244770429984fa129c7288af9060e286c59283cf09a627042878b33082209c42538a910566177459f885f01e20a643358dc30d5a0a147788d5c8a1f09f42538307143627041388a9105660f3c2698b250bba04b442f8ec914010f3e13e84a7164a2a441838a1b161a270415982710c82217a13ec27d0f563944253830714ee08243d982090cda0f3c47e895112860d7c0dc86c8879f0824336850f0daa06ec1af86dd079e1b0c33386c91dbd0f3e1e78ef28dbb1dd450c46d5841219b44dd89a906be06dc364c34d071a070c68c466d92721b74573899f0376198c77686bf1d49143e277892114de261c53e89e3151606ec1a68271079e129436084810d4a0b9a13ece51060e09f44ad8a9515fa271450f8ad703760d1c389427d9ca20c1c277827d0cda143c47e8951129a242c49782710bba10441a3860f0d721d32287ce51060e13bc13e866d0daa134c2878a1912de27cc1c681bb068e3a9439986b90d86016c3678bf30cce153c08f81ed1155143e72885cb060e13bc13e866d0daa129c26986030a1e29dc364477593763bbc0dd879f0e3b1d6c75246c9838606dc364838d036e096c2cf8d0c8d931b244dd466d92721b7457689ff15e63bac4cf450f89de24845378987150e278c532850f037617742088271068e23b213ec6d51ca2129c2e584d30bbe0c1c09684150cfa131c73784e1073a1c243ba866d04fa0c242a0800d065e03540ee81c90bf222bc77b871d036e06e447e471d9da61c74361896f0cce24fc145471d8e3a1b241a38996915f29bc4c389e3037222bc53246d59ca20c1c36a87b392b62a545888afd138a287c1a681bb0e271e7c33186bf0e251b564d584a71ca20c1c53b84ef1dea2c2c0e1835f1dee1b5447e894d121606e46d946d59dda13bc36a874d0d721b04367869514da0e343d98d1894db2c7c2418ac88dab3bb42778a6d0daa0e341378d1903763b4277bc9ff133e06e43644eed869a3bb277ac921130e2a1c53e89e3037636ca536cb1f15e610341a68a6c9ddb0d2455444a58bbe17ec15884a49b6709c4277840d0bba3bb2547c6c30c9a3542536c1b7085236cc752491f87de13a2287ca6d13c2247c547898514c606ec2778271068e143c361866705060adc41646158c2a1ae24d5ce5113553b2606a80f11d913bce7528347156d1b764cf8a6f0dba27fa76fcedf13513bc606a811f14013bbe579834715913bb630786b91da52c2e58589a9160e281c76f8eeb88223ba62ee82711c9d3b7e4a18a7d0dba281a768c9bb12de26d44d4899708221774241834918793b2e06d82848ed7102c3b542098bc6134c2098497096a111401b836301be0cb4104818d08f53a3e24b8e268cdb3a3c081801b04fe19b275cc4d3096922ae17b815d04de22aa74fc3410a1d3a66277854c9ce308747348ed29cdf3ae43364e698cb61b0a728c5cb1ca938ae0dd85949c1b07442934de587ea13a2663c01f08492d362168db30e9923ae0dd89188dab0e341a682e7198e1a8c08f86d511d60bda54ec5df1d3926ae09684cf153a2d346f284c70cda1384271827f073a38344d54dc990a20df25f9cdb10d9e2fca6dec34d05ce36de6d98510969b002c00d8b4c894f150c2534da995fe36863068a6e9b0f05640ad802f01d135ce06d88b09abf17642068c3c90ab21545618487107134ee04c840899df12444cb4ccf8aee136434b4c97819a040a63ec41d1cbd30e61fa839e985310742e448558906124442a4b4d81d22d3243ac271036a21d254ec12d099e2a725facb4d006605725f9c38d1aba12ac2d6854b89b2152c2bb86968c83036c3204a9d8b8e108c336800b1539129e25384cf19852a861fa839c9537136477446f58aee182a253c9731542090418388870dea288457f8ad915362ce45a38271068a129c58a82e68f67)) (q (ReplayFast.packedGroup 6 0x2dbc7d48b6d04262dc27d4c215042e2f3a5f6c08f011a008c1884bdd97ba15245f64fa7887e0d925e6c6731c092dbe5b78bcd04322fba73cc41b09910a1e73c82869f4b007c00e82809f4715bc72b432b89a20d5c1958e249eb30074210863f1eb213027d0c05700b22ff25b4c57306ba2da2015c20100563e7e11b80af00f13e7627c81bd1c493e6e26e8e4880533b0c014855a9f331ff47cbc81901ba1f727cac3910ab13e4e01c81c69f23099c0e14f8f938206dc47e4f8d837206d44ab4f8b8b5e0a0a32fc65f0cd51b3630986cc9baf00e40e3801f06c914266eb85089f132adc06e88ba9f0f01bc11c43c7878e1a127c2c4ed14493e0e06e88c29f0300142604f7f89ca18c246ac49310c1223646a80db11193df6426847e9ef709cc0f782ee9c1b176c7064f799c123b22293c2710bb6074415a87050a4e1b1432e4d0789f6341a7bbc06b0471046e2e7811a8e3f06e438f4f7584e21652154c53b1eea0aa42e44f7584a21f0a7b9c33b09720e8a72dc00b1cb539be306882e939b13441ab84428d6739bc01043fd87fa0fd4359497b88363bba47fc1d104ea0a5a0b3c8ff12f607bc4e6416182ce05845cc4f719cba1a5a79ac601046939f62698f349b0b104c7138443006e361230ac40f09de0d34284838d0c29369e01b844299bf36442068da68e1f10443874ca989f639f262dcca918b6050c66f4f6f877600bc73a4f6d89a611227b5c57f0d653da62ff81589953051462d4c9d84a20752127c24f041d0fb61f6837a98cf13442254c41988232a40a08c9c98b7319c09f8c5a939706d40db89ca9ecf2e7c0888c009ecb2f6c0888b9a9ec73aec1034b75891217541678b749ec30fd43e24f5f9d76365a7aec363003a038a384c709098d033606681069eb701743fd4f5780123d5a175c27505d53d660bb8132998b05ec0824115822a33127a0c03900420d547a04f57803a0d8a7aac01f003a0a04198424b9132074447141a7834e092c0ea4f5386de076c066809701fd3d461f9833506f93d3e20984789e6315947984f4d8ade08ca7a5c3950c7d3d26060810284a7094c0ed4f4782f204127a2c0dd0d693d0e26583e69e8300e40e44f3f8b86130c263833d15413cf62678e569e7717a430584dd1e730fd41cd4f378ace395a79acd590885160e3b385830ab137fe2038dfe9e67107c23d467b80723202254c4dd1b7d0f9633d84a886df06a40ec432787ca0c9c1b741af8416081c0d785589e6313d42ad419d89960672797c1b9069d3cb627d87989e57106c26e847e9e5317142de82ae9e4f09cc307475397c2148c60340018ea60002792c6bb0da23a0c74c81b303da08ca613c5810f411e662b48c26800300043cc4e7d8ac6341a310c0750c4136362ab8d8c9c4b15c4712412b899e04aa1eac4cb1cf90f4e1ea860107a500fe026803e84bf099412f809c9e471e9c7034e4b8bbe392a790c36d1a893c7e06e8e069b8f371c31b8e069c8f16247234f1d871e130278dc305060602726c5cd8b1621307e0358c1e9e33156c3b8853a9e2f014c02c83d89e2b015402c84c69e2703ec23d8f11824a11e2787c0fb055d3c366a584571a8939be68f8e6e9e172a045104081811202020b5c16b0ce13bf60af815b01863a5a17dc4f905f534e620e833e985317c46144d3193520b9c4dd47ff846e08e4130820e85ab0b543ff421b83de086a660cbbf19822e1a696c1ef1d4e1eb42a64d0f86aa105c2244d078afe156a670c5ed19c10bee2b582fa990734c469c82151915320602c8efc98e331c46968c83042e343a638cc71042608646404c7198e2085468349c98106023c136412b82562722121c24304151d7620d875c9e13003c1d14f07801e0e72124c2430492156a782c243040d3c0e0f782e89a77021c69d4ddb812e376a780c1a104193bfe044809b081216925dac56b09ea16642ad4b3182ea19c2591c1ef17691d56591875516613bf619780209df70cbc3b3839a919f233c7784ef9947a123c52543a1874213dc197851e85f7002c00f82fa9de73bcc5c84ef783a22c3a77ac26704713bce5d5810982122f22778c2d7100d273e4e789029ddf0cec1cd47838b8e17143c14eeb84a2075a3ffc2cf05ae1ffa092c3f906ed034e092815902da034a774c39307a13b8611783d095e7133c211812b15e635fe55084c695e7133c57984c3073a04ac6bf4edf824e130a768c767073d17be2f78d1f0b91347668e8bd09d9306d40f34ea7836a380a74fc0cd0b91273e4be81ef139d39be2f88ce09cd3157c2c282069a3f09e468f4e3b81320dda6dfc41b15e536ce4928a7e9a3b34745fb4d5d87e2102268fc27b00412d261f78408962b2d2455b4a7f962a2c4a53dca7f14f534760ef8be09a3317c420f827b0b91332653e848f14c92fce14085c8915722ac16382cd10652c2e07e8e3a818b031406385c88c4313543104af3899e1302578c27304e2275254dc0cb08f529fe16382cf152d29ee4e382d5130d29b60e88b44940301ac0ad49c98846130a33ec2bf0cf926ae035823492e715a427a8201059716042ad42bf85960afa4b8c5cd192524e6035826504692496492848f09261fc2492c92d092a1fca476c271037623161948282915f11ec0c6847491572634169880e8f67341c68e85491a3d1e0e19f89c88eeb0cb41bc4755871a2bc23a4c6ed0be9) (ReplayFast.packedGroup 6 0xf5e1eb8faf0a3d0e1e3458386975b0f343424b97877e0fdc3cc416182c22eb40b18b96989b15a428181ff0ab5186e1008e4480c7313430d80628e03015c3804b0182ea0bcc08a4ae9955a2ba41a48b008a1b13b40dc850c9b8b37142fa4d75800a35da1f2c3e51ae9402620d84789947328c5b2413b8276055a628c15702be133c598413b98a204ea803c9df15b140160dd8cdc9c1338240f5500384b606dc38e5001837231e46c24f7f89ea1512788c4ed0e893b761ba853a939b27342e18e249b0b0b1c3c94cef8372129225acedd1b750d464038cef135100f62a185e30826125c25a8f7f1b96361401e83511e213a7e74f8a849bc70b6c6e54c8d8bd20cb414e8376979b18345174b7b89e23832446c3f707350ebe1c683ae8c6f04445bd43e5824a39aa0a3c1211e3e18dc0a342eb87ca0baa047c08f1a3e17c46f14853991a36ea34ecbcd0d39203e407888d01b2035c4d8480f90a61fb406e880e9fff17147134ffd822a368c0994ffb84e63dca7fcc2a108f53fc60c088a49f7f106c26e83e70bd218f423c4f7f8bc6361423d4f59952a23940c0886285133b741444e7f8e8e11a431e8e7e9ac716047cd45c18b8216ec2e3846c853b139414e41398272131a2a9cd631fe10cf619e85529c6b173c71a4f4d87263d622c1c5630b052bce00d8af2989b0f7c626466d844e19b2357c4d10d5d3bd61338f4c8597158c1654ee98ade3bd26bbc4cb1aed053e0a78fbe9dbf17a47bf41738ac63daa09dc17302750f1e05883c6854f00d41534e698ac639a26e0c56f0ffd2bce0048af2821304340844c21899a3ba232bc4f70cad2c1615c8b04866f0cb419b8448982f070c0e381a11e692e8625e8ba0982700d46e04a7f982629fc1c18381182d304e76f8c13070a30827fbc4dd0996100425f8d769feb125c01e8dca9fe715bc08d4ff1992a082247fc5db11fd3fbe38b818b1e353fb66f089389fd713843184fd38ade099c7e98ef49fd313cc7124fe78bf21c5a7f2c54306bd149627685249fc7122c1c3442f81ba10ba0a3c0dd028d3f86285875b1fb11586271856102ea1312013c09d09c2163c01385618c02316a013c4c50982009c2e182ff060e3a242b044df89be31127e6c6031f5208e2583c5cb0bc625ec2e4485590aa2adc425848b160d3e9e268844299a710fc7e64c4b806e3e9a109ccd30426312a7efc63507ad1f4e27987d29fbb3e944284fdb88f603044574fd984e60a22499c1b91fb11fc647a87f10a86150449881b912660b3406a8fd998f20a2a713c2af04a23332199c25103b501262768048807b104c7138443006e0d8c00e8333065a11d423d817b01fe00f43b24d638ace358a65fc565197d3ec67d8855a9faf09d436f4fd586d611ea44ec89d0a153e2e0dd86bb1b863e2c2854fd38386071c2b78e148ca3187c3284fd188d233127e7c6d90a0a367400580e28b6713b42ec85b2918b09cc46245338a66094a0bbc5930c1504e6099813902ee13027e6c0371c3a0d92669c05b0426332c10c8cd286eb21441ba4fcb84a239926b7c0891add234601b8d82909f234442780d901ba202a427c84f01ae26b27e4c0ad00f93f1e1ed84cd07460f4a7e2c3eb073537f6041808d03251b360638dfc8cf323fc3668e0c8a9b153433c82e89f8715a472b4fc18ade061a7dfc0ad1f7b00bc03c4fbb90a20de2311c1b90c453ee60f682348f8f157c11b83f70f8d2dae2b38b6a9efb06e47be828a9f6f179c2ef85449f6b0e547394bbd97722ef40ef8bba8e3b1c742854fb38ad2080411b4f2f89a218ba4dec9bd11f63b5c4df4f2d869a3cba691c57f1e5916162c28d229d033a04324435986b2024a7d8c1ed05d13df63ad850c9ee706e42ca4de58aea08e246ac8d5161d2e860bb8de4878305dc33841138782044c5d0810d170d34462e68d109dbf29fc6114eb784e606ec7bd81ef0d06050c1444e9f88262732710c0dd191a10ba538c4d314e137ce0d98ea4877f15a4100855e823302c403b4113877e044c08c41f1807207c2666c1a903ad167673d8229067216742ac4cbf89ea147a65ec5690471155630285550b91316e30585bd0ab1154e1fb85531d6d31361bf8df288db3aec10743fb897211b47b9437d87f60df2624c85106ed2d9e0658e9e969738847024b15813a391c312863094ff30641bf8c2e91f329fc43bcb1516962d9a436c4131ef91fce2498b0c8ec7316c3b1421789da14a2109c7f3042e084c62647f39892085466647db8fb61fcc43b80db10d91fce06b80d911f11f6e3f987db01ba1fba622c4cf1dbd30fe61f8cbc9887310c65f83ab1889310e1d683a71885067e2e6819f038d3ebe01b80ea9f5b014c65882369f570fe43184b5184ce172c1728a7b16a123463f488d101b62222259c177096604da7d4c0b107922d22660c5c905e2157a08ac0cf0265042e660811516fe042c5cc4e61877a12c47b04e3588261f4a215c40d090a10aa62cc5711c691e1e30687868eff07bc02c805300ae015402e8c7f18b20e34090877e98bf051462f4e3589a20d5c78b4cd980a6015c7304cb1800e005c0e34ca3842e08546584c958aea358a3ebc05900ae1f5a1dac05d07693176029805718ba08d23abc7571929318e6318cd90286328a62ec053000e015c00b8573038e08c2620cea71c6a086a5b8ce091c052dbe62e8c4096db))) (q (q (ReplayFast.packedGroup 6 0x16042b18c991ac60e5c53c849915a6222c22f8aa91dda22ec497805d191d117e22f807d015e1692445c0011ac632642b18581012a34ec370840901620a647748deb1f6e151429dcf6b09f635f429d412ba062051c267888b083617a426e879d060204ac62280ff0e8d222e0a39031104a214e51e8a7915a60c0456c8eed15862b5c4f9891d081a13bc13a8c3c904b000426785810ac6326432985b50b6e3fac30585591e3612f4135818b1ed228040ad8f6f0b490e5e000809b011602641cb47a38bd239fc7df455188360c1418086970bbe133c095855109511d2655287491069154672b80ff0aa212fc23f479b958a126c41d8eef1ae11d2615890228647222c3a442e7899a18ba0c1c5751cad051e00082e70ada0c8c0a38e5106020f2c2a0879b0f462ad455c88b513da2aec0c1841115663b7c78d840704d616942c0882515791e8e3cd82e70646051c18087a315a51e6e3cd8a368f4739442a087a31172265456681b901ba13b47f047a39ca227cc20787a303062b523d1c88319ae22fa3cdc323028e28fc51d8541081e29044bb8cd7060227420a3c32305ce051c55a8a371572297c3cd88b5024226440dc82c71bf51e6e2a08abb0b9632544c8862b1259051e3cd8a3d1592299445d8997028e20e20c1c4ed04ea176c0e887a3199e060a3cdc3230b960b9c64a8a3d15a6265c49781bb0a821e6a36ac27315aa1b54561479b95aa20e4276902c8dab361433385b28c5724146c24323956e40c41738323000229e476f856d0f363c6c203826b096b28d42d2432395922a8c3158a3d096a18ac51e8aa3064622ec49786d5132d12d656f8937133a3e0c0dd84b48647266419182cf10a52a8e17390310ada1354301862b147a2a8c56f8937133a06ec25081c316bd2a8e569892f132e06ec55185d7155b0ae46e24aa3860227ca36ac1bb01ba1b546dd462b956e0b9c8188aa3125628f43158ac8954700043a08a791dbe3c6c2038aa28c5722ec090862a954f00043a082670ada16042d28407080a3c6a551c095146b161c2a2492b992a2d4468b87190342319444ec001192a2d4462e87190b6e16d42b685810b0607ec2d28dff0c151e5e0b985448dd3135479b44b5896a3f6236ac6a30d4e1afc333889c8d3b07b42ad462b932e3e2434e8dba859335f478c4147859206040a342e78daa0b9c3158797155e2a9c51a8aa315561ba418089ea8dd3103c556892b0a96176c37447978daa0b9c315879715722af418089ed104b1c7c4c847978daa0b9c3158a7706be2b6c1808001104a2b8456784ef0bbe1e5c1a685cb13e21504566850903a21c9c205840d0d720dbc56086c51a4a3b7c78d8e0d011215242368d2095c30d346ef8ae1060227e2570c40f0a122b8256dcacb147e2b74207838d15b6152c18089f48a9713c42a5462b8002177c2e585810ac6326434b83031b4a30b47e18267189a025426b86171f9a3ea4315861918a10b9e1738aa884373b5c0db825b04361b0a811cc91131d2ab62a08aac985b09340d781231ebd0b9e1738ab68a9709d42ed86bd185a1b4c2a542e78daa2b4c17388252046298c567834d0e9a1b0c3338d851329408e1a68ddf14d2408c570c54115c1408e41e82d30e4e1b0436186a50cce1e3c4e248259476377c52142e7869a16040cf86971b4a07b441290230d720b9c33980651329408e1a6899b8e4e14440dc899a85cf07b435c86c10ce61a94032835105cd209651d8a41081e1c9c36086a5085a25dc06d88249b4b39cc81182ca8dab1b5455446e989de1af433b86e90a920ba2495c273131d1ba635e860f0da61ae474c8ed303da07bc0d98ef51255067e000879d02fa161c2f3856309f605cc65483fd08fa048c1cd8ded1b4a3c64154800d04d2067c37485a48dab40c456985450bce161c3ce83010606246c5648ab70bce1b5456b491b8ac613ec0b983fd08fa246c1cd450989da09d42ed8508a067160418085450bce13ec3ce81731e7211f4181891b803e246a818ca650c1a2b627f7c0011fdd40be0658dd49bbf0d341c68615199e1ca2055c0ab1bbd1b561c6834d0c2a1b543944eef856232444cc4cc78036331a091c5bf1dde4034091502d81b63f827a5c5c50c12156a328c0011e9604c46f483950ac60bd4328855d182a101c03480f4a0570d743de84488e272afc3898adea053144c2e450278b92187e000861e9f073e0c55f4397872e009a812cba10ab1408e2808f38a04313742e5831b0c0635c4265849a8f2b16343ca501f82d6057a031c45700c52d9e5b38100a03b09cc66e501b8a46353280cc6530411405e2b4855a9ecf017410f4487890e3642731c4cb1cc50dc61b88b9c82232ef47b381111eca077c5ce50158ae6046a3c7c0db0f1e0a1268bc0751bc9344e68b8d12a027078c5e74bc1821e2f0267ecd1319fa345e2918d16a02313ec2c68da49403062c5004eb78d721b0c339865b0cce3ada7c7c24d0b813e3613a827312dd34de269844a8df31be414d4cad991a11ea636c94d090a250a631cb3f03de294a3abcf8d1f1d05160a287568287318c0a181411959318e5b2813f18d931562a48d36828b318c0a2813f18a9086e32d821a87e70fcc4bd8d7ca01f2cd41738b0e851310bc06e8288a01b12e41fa8eeea01717c423d8e6b0b8e1aca614cd5908911ace61486b29f5f172421184210041) (ReplayFast.packedGroup 6 0x27be03682c51fe62b4c2a08a3d11762b5441c89ef132d28e64bb89d10e3e290a4f8c4e302ea06724f7c1b909da2d7a36acac3132e104436a45b393b225944f889ef04e6361420886670b65266e4cd89d0932b26547fd8ace933728e451d897714821eb62088cd68ed727444fb896509da09cc67746c984d636d2251c1ef09de3b941c686d30ed63012162cad920620bfc8188301058a2b4c03684a3147a24bc5648f8d13e6265c3d681bb082a132c15c811f0d92266c7a184c70da60b241c58ab715ad128e0368fc115910b168188301147a2b4c25182c5024227cc3d6c92f132e0ae40dd8dfa858b22ec5698a3d094627cc162806d06ce173c2698653125e2b5c55489971dca1eb4475499b925e2b548028996894728f456989f304ea128c162899b132d128e036856f03ea128c5d3c19f0a890b262b185810bce13ec1648172858b0b1415c8800974307bc6024b9384e233725bbcff30b9e134c80c4b61985a36925afc0d71fc12c563cd8230960f1ae43678e98857b0b1c4b282bd10011ab641c8ac313e606043564ab783de2e9a557c17d1557242418847a389ba1e8a0b6c16d020927ae272809c931f06d40db89988b273d945dc43ab955627ac4c7871f155d0ea641d8801102a1c7c41e43a78bf20c820b5c16b07560ea41d38c84875734fc1d68c8682d732246a383ab1a81057616682c112c902f62ef84d30b9e3db405e8b0702bd02f67b68f5709a602f42e7818b162a05742c9816b0d57138448e45938bbe173c34b891d14ea163c2c98ab71b3a1aaa58ac5df160f00cc1b1833115c30c047d24adf86022fb448e41778bd213940bb4adba03e0572566c32115830c041704ab79aee2cc2547c4491a6e104c24f499b9ee62b5a2d9c9f70b6627ba499c17908fd1e7e0dc897e867b170c2e38edc80db01b417f833c8f1f3b7c48e433d867a2ada03ec0af00f91d6e02e9002867b0cf453244678eb6143219ec06d2062172c19e84811ae2150415884670aa62b4c56a88bb132e03744994721836e142676b825b151d119e818833d090235c4158854115a63bb44cd86c10d861a9433389970f1e20e219ed0310b9601b419e855315a6265c2a08f8915aa119c39084ed132e3e24564840f17521422233cac3081a06e4233472189ba13346b1841b1f010cf6818806d15a6265c5548eed0e420cf43d588bb1f120c1c21789f30d4e199c5c9433d95522b4c19e8ac915821d5c6de472195861c840dc86a70cce1e7c2844ac18b0208046d28696957b13a4045873b1545266e776899a867b0cf45544001800230a2380c0010e012ae6000900a956b00047d746b380021aca559c0011825023e000808e8d9b00043664185800206122c2c0010b092a960008dee8cf7000433d4aa380022c522f7c0010bdd297e0008dd2946f000467f4a3580023dc2500c0011e8127b60008e7c84bf000412f491d80023c6a45fc0011c8d1e0e00087829173000464048b78002347a14cc001053122d60008daa8e7b000439e4171800205c2445c0011bd9214e0008ea08f5f00043d74835800230aa3cdc00116ed185e00086168f0b000460a47498002397231dc0011c51098e0008262813b000404e40218002008230ac0011ab115462c08201090d142618389f2899316043cc82010b8a16f473982f71742182a25fc6c71c19121e6d2860a8847037406c8800872f140463e433d95ae377c5644147869a20d2095c4d90c2901b6243814700da04ac1cb833d157228f44c88541157613b40dc8273093612921cbc0010bbe3fac2e5841b09ba3b3c6b18f1b0f3a0c0404384230f46132426684bf073a11fc00e80fe867b01b40958487028e28f419e8509099a0d7c2a8863b067a051c28484cd147a01b4095835f0aa2150420683968aa3000426686010bbe3fac2c08c990d2e0c141319021064217e43a48855069a3062284c33d00da121c51e85090a8215440c186e391762b5c56a892f132e3adc76b455180da121c2a08509067a154431dc8b7158e2a941a6863b13251546206850900da04ac19e8a3d072f2b5c55483970bca12043c2450980da172c329439795863bb44f98ad5081a142219ec79b00d904ae55b8487028e01b42ef8feb0b960e5c266812b083613746b18f9b0f3a108c264833d097e0e74583847f003a3ad21cbc487028e0e5c095442382ea04cc2118ffc82572b4c51e806d0a8204ac5324487956e01b40a384cf1f461b8c72888250aa2214c728892f1dda2b5c56181b71d4a20e436086a5090d214e0a3806d0dc639442a8879b8f3628f22a8c4dd0aa11b8e0a38a3d00da2b4c2678fa314ca24bc3718ad70436150456a46e39ac61504095cac3132e103436a406d956e051c09584cd00da0e5c0a3812b00da009c51e8ad315b22b0c56b8997081a175427782731f121b8c2b0c6a5085501b60009031025615b40a384cd1aca180c78a85b51fd6158426e84a91e361e741c98e7b080e062c03684ad0802312c0af4561828e04ac26690310ada180c412892b147a29e424c8ad315ae24bc4cb81ef03762d847808b5e872f13743ce87a2804f00042b6858119320e547da83970bfe15840fd8c2b1b6a009a2ffc56d0b020e547da824d035d04ae55b8147206204ac4458853083617a426e879d060a1e8c2ff8ffd099212fc250840090a7222c4299030911704ac818835f028e)) (q (ReplayFast.packedGroup 6 0x15246958c551a792fbe6818be897cf30345f581e318012f760db8bd29783022404b818e80c7320c66a8d4b191635146a480631a852ee65f48be306fe2f922a4ce2d180615245f74ba997ba2f9a5d0cbc117452d86432848b16552d7e6058383180d0cfe2e2833e95e73a2c757869680ff03641a4807f0e9d2b961a48db717652b7e77582ae95bb19240f547ab94be22dc3b24001865631641ab84d10ae2343c4c1803100023e7403b808b01620e8c6ca44df8f56137a56bc4f11e4d10b62d6842c95a7015c029823689bf17a426f4acf8ade015c7d64977881e25da4b8c57312e12b2e66c88351eee0272563cc09182215245f84ac58d9614a255ec38d186129961ab8e62857f39bc30682bf092a299255cc57106a630824bfc1b912310afe15f897e95530a0c2d585f49537128445742bf857e2a6a550cd7b00092a6e2f982c31c82175c2fa86ed1b8622b415b8e6e94cf091412985a481bf038406f8a5e8d4309140ed82531dfd0afe30685f30d420afc44385d70bea1bb46e18a6694d313c47eb46a1857e175c2fa86ed1b861a82479c1b9036e23ca350c5f31c82257c0dc86a094cf2d3c7208a67105d27ae27389ea94cf09c4765487190e22212069c103020a032c0694a6391c2394c5484539853a14e23b5c4f30ed51b262b686c894c30bfc56f473f991a1dd219dc3f506750ade15b873e93f7133c71e429d8bd20a72420c4cd1e991f1e00e8af28e730bc47c746af882e1aba371c7c70ab519e62ed86788c47178c7fa43fb859e188a19dc33b07f500ae2b4802a867b16fc19e40f186920d1c4fd884101e22b92076c6e3073a02640768738947f0d241a3884090a70c2c184885289cb139448e4709810e1c2251dc10d053528e654d85c89453199c43a49ef93de281a1f8c3ef07e2182a511c5d50bae284a4fcc4e71c9127d62eb85d3144527be2428a10825f04bc0be84c48f3f15bc3cf8ef493b3035c6e349d189e23b624cdcedf0f1e021c0c5829892ef0e344bb44df89be1374322499998ae2c32493c5d7124d26565878561164d1fce3f9885e9327007420e88ae931f05f40bc847692ff18344f1497784ea2e824b2c79f046522c606e88b092630f1c11c4909815a08d247ac57503e923060588234917b07bc63d45619e3e03742b08664916b025c484483d8baa174c4db43dd86fa0f74305482b815e3ef23e5cf3117fa163c1cd474789ba132c3a3465589ba1952249c2d101b6124c3e548158b9a13d468c48018be23c4a3f8c8e3030221823d6caa100091e7e02282348ed713dc1f24759880e101404e4739833a0fd437147098312133c093873889bf106c26f41af835e1572371c415099604e406184c68c7b36fc31e8e788dab173c2e446ad8b9e10542e4459d861a0272251c3a911690eae119859d04690ea66d38444858b05f404e42bd81f62ae210dc0c1055d061645b85c882cf10740c2415d989e019205ec07509aa056a036c21b0602086c17f806d058a3cbc03682c50436177c05e816707963fac4f88263082a1b5415e81c30b9e0eac2a083a906de057468e43ab8bbe27c426584150b9e15042fc8ffd0e11059e36a82bd058a177c10d81c3079602f403685cf0dc6372c2a08413007a1e3c158836f0946134404383a9026e0eac3b5879f1472265435688f50242263c02e8ce919ce1d640e881668f3f28fc4988acb117a266402e81210eb11dae03682c50a82125c3b589f48dc71b5415e80bd058a2b4c2a086e313351b5615e82c500da177c2e785810ac61a5c2a581871485152e2b181f4857b086c1e582c50bbe01b42e7856f04ce0af42a584130f1e02242368ef50bbb08d40d2859d8062071a2a5c06d058a086c2a08fc115a6266c15e8f2f0a950af62b7854104ce3f042ef85cf0b021a5c04a83050b3a0fbc7e684e90c32125c20988ae817b01b42e784d31fe6194c104806d0b9e134c10d8653058a39442ef8ff51fe6070c15e841513e202f408287f109461b540db879f0f5a1c7c4bb89930bba20023d6cac7107a03c45cd479f93a2259440a89f904e6057471546d580da173c16285df1fe6134c10d8653057a10542518e51038602f43f88ff513e2041451f89f510762b74562898f0bbb03c40f78cca89473aec10642bd858a177c728806d1fe6134c7fa85cf0ca62b4c51e892f15922b0c4f98ad7132e1d5c5548f8d0bba128a10dc21b060e0af2356c89111061c7c46042bd858a01b46f1821b00da3d1c5bb8a6503220b6c15e86ad117516ce42886da843701b4162821b13de2b4c3d685cf0996194a10dc2c500da16cc56989ef0b9e1b546e58541092e104c415821b145225fc533879f04e6129627684a490573b7c14f82a51cbe0e5c36d8e6a8dab1b543d6c541043628a44bf879f14d220ac13982cd0b29086e10d8a3c8dab177c2c0856319321a5c187830d157916ce56989ef00da0b142ef85b313e21b543d6897f13b21c7c53447ad80da2b4c16285df0b6615044f789f10daa086c51c46d58bfe2b3a2d9c06d058a378c5698a3d147616cc36a8a6114c625fc3d68a668dab2b4c1628aaf147628f415e86d51329086e4978ad504362b5a567c6450b02158c1888089048e2ade5a485a4955f160449acaaf0d2d23d647a8ffb1269290e2c0856316c129062cc869694772abc3ce454b95522b5456489f315862b5c1c684110a95) (ReplayFast.packedGroup 6 0xbec0ec82bf0be6087c214442f81ba10ba214c4ab091214f4214842f01ba224c1a28890885f16a46c085f4885310a437685f50b56174c458889a8853370c34f842f085213f443744ab92de122615f814b0a7a122454189c30bae17d4375866905fe23fc4bc4489829614f417d81d9057e122425582671a3a35e460144ab8762175c2fa86ed1b863d1443c44898a7a123c45d8ad51e8a0744643865c8297233c0a543b585c20c8210ec5f30439052e2f982bf0296091677a81a7043f099c10ec2e11a39052e467821d04ae0afc0a5853d04d609141da821f125e1d2c244878f12990ed66a987730f1d087e0da88750cc6192c32c8ec9043e0744125805d15f5091650587610f1d052e0a5890b029609142eb82710bea14f464289588297091410e8257036a0ec44ff88990a7a0174340814b043d0ec62eb87a710e90e162c08f30848b23f410e807d057e25bc442899f00ba14f412289c303a20c64639421d919e0ec4255853d070a06d410e8ad5076a27ca10ec385036a14f410e89ff15f60ed613881d10cbe2c1210ec3b109120e140da8481057e08746a98edf076a287c7838ff714320e345eb421d836a14f443a86630c96196410e824b03d1087629e805d043a07a40e88b27076a2d0c0f782ff14a90e161d884810a7a15ac2e689c3133e282c47e841312de22144cb8edf0bd2074402e836f070a1a4c35b83b5138a3c1c7fb8b7b137615dc1c6845f18ed0ed62b58cbf0b021e846b18efa870b017424083b5138a3fdc4dd838d07090ec629e83b111fa242c4ac868103a217d43758c878cd22c121d8c53d057e0ec40da86811b8a17d43768dc310ea0bfc4ea46818ba6175c50e43b1932e14f42b5896f110a267c4e185d700ba07442fa86ed0de61a0436583b5138a2dec27885770a5216941b683ff136a0ec47cd838d13750ed665f8a6506820ed2642c1d10dd619a414b4385870a0eca62cc4f11c9d1ff616b82cf0ff9313e2b9823881db1b6407643b587fe0ed21c2c385076128e620f8a388e5f00ac0198fb2865f1604397832f0f4128e62f48a388e5f160439787a0982b16046274be58aca16040c38c4e8b23159465f84f506c2363c5f2859118b2081c60a4c83989a3ef4044820e98f71cec2d24c4f8f4215945fa85a50e761f125fac5971ad61e825dacf0517690bae09082ea97cb3cc43d0820701361f1258fc06b1be12c6e2cb8a7e9613331c0d44b078a5e1d92296c52d1cd51e1e3c387d4960714543b241b183621722576c4cd03a506c60d886148b3b0c3c2ce4adb8b02313c73947df8c1a1f7a4eec08713b92b4628085810e5e39ca42ec85d071a211a23cc2f502ad03266ad80c908f1116622c8be48a7716042f3853a959713347194945960e3b4a2a8c20118f615420a5c14b0be925060e8881e89b7069426d48b38ade2b2a0a6c9451282251c0a688b294cb158c76248d79d763192465c57504be3a4c0378e1b18c923262b7808904c209344b2823507921692421c5691ed61e541fa830509d120fe62786028fb31f6446484111195204e46785f4897f13bc79284be8fb3103c20688d68003299400047c99d222c420d5c1d9034e06ac165448d816e102218aca7f20610a3e1478ed30d721b3c18a88270fea210c7728858862b2bb4246894d149e3b9458f428f96521234431410f95b62b445fa40a38146043c147881281470dfc05183150e051ea61b6883e8e3b13b438e478196122c6c1b68abe8e272c0c389477f871a1cda1e8c58107a11d462af85590b223aaa3a1c7d90e861e043a887a90efe1f22640cfd10c8931f657f834d169d31ee2de82ca98b3003400585910b1e081c1cd855e8d9b156c2ae8501073504de0ba81368183008436680c108f1260e015802f1f650f46732860a8233260c017811900ee0f440458df898af328c657406186620182627c4b10c151cbe79c839b0132021230fc72f0c3d312e08c83d0988b292c2428a4e95a300cc62747a389961e8a521c5810bd2358c5214ab18b02290e521860a916713b47eb41818302239a41dcc4b11cd187e30f86ac906720cc62588b2906f2b8c558838d15a1077604d81dc873339ec622801f0731051e41b8147107531560688fd10339313e56d807b010e19c219fc5c7067d0e662808398851f1c0c1478bb8989b3e7c1194b03989a2c5c1a28349160531361a3834915d5312e0c08a96988b0ddc4268e7b013606ba1ccc5631cd2156209cc01d09960e6409c450f8bd2163c2874aed891a2bb2621c231047215a42364c3f90a211ea61ecb0d068a2be2573c34706922b9a087c10f0e052ea620380ad07a515262a48ba8985314742a24bf9985211e2422cbf90e05205e40b81d11089304e6098bea9863106c72f47e983a21fa20b3cce102ce00823b7c76f171d30be6218c3f197530b627d8e3497032e040ef8b82985701741c68eb0985302646ec4c21803a0d925ffc56b0a3d2e9626984d506bd2e8e1548544974311046614b5f8ad613e428f470d96be3032147c28f0e1a2e8a087c0a31742043c386c70d17492fee01c836296c32d848034bf99772078c1bfcbfb17fe0dfc5fc4b6193be2d821ecc4d107b10eb660c8b79075a30ba5f1cbe507022f8a60accbf11722ff2609cbe9070a2f8a602cca91e621512601cbeb19d62f6a600ca7f00d92b1e1818aa28a9315240f18ac68a93))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194601182d1138a25bc2eb85810d921e3c16489a912f226d440089c2875f221444c85d7119a21e445281bb120237121cac395077e0c8e2e1865085a3141c1688da106460b443a381b3075e09c415c8cdd15f619b42ca8afc8cdb32a40b9857f038619b404a8fd3001a3f147cd891a875f0b444ff4323933e0b4615f88cf05a21d1c19181c303660ebc7e087a7107e24bc48c483f943a179c181879d05fe129c5788595143d1e9e66e82ff15e10ebe3d385f3140e3c2c21743238e8e06cc4b781c306463f044dd883f1386161c2f383030f3a0254253806d07fe0ebc4e2483f89da074474081e8864725bc2eb85f313522a1419142d1910a0b4445688850e8e06cc44c8271107e1654472483f8e8e06cc4428893113209c466e85cf11c6158c2c0879d0bce0c0c0b9883f094d224e44982d185720b443ee48939132175c466890106451e9e48c86630d7e1a0c28847478f4e1d1c349895e8247170c09146b78d6e1ffa3d3c7a70be61d1c53d47a78f4e1d1c6d047a791260c1c30687470d2617cc72081b9145e1e9c462492f8cc61afc3d385109237158c65481a70a75224e3a382be91232b44165474786021d1a3e4c34711891e7e1a38aba828f28fc0a3473d8e7a2c523a3c8cf04151c2622283a91eba110a01ec54100791a0e28387a68273105409c45ad856a25fa255c5cf13cd0cee2e1833a894f15fc48d43b184ce1e7a1cfc5e90e8d09161788f4a82bf056c0af80c31661082e1808693048a17cc105856f04ce1d0460f830506062a8c147c5e70a89082e12283b10b02161c10584a7073e08241478682873f1604497420b8762160434982450412162c1058589073e129e2c08209079616242f98709112622fa1d8c2450b5a082425584a7125e1f24147c20903722bc44488595143e0a3c1d8492f8412008c2f982e113351f263e489c4894f16b43498245041212ac0e5894d094e1e7461c892e929b1a4c12285ad041212ac0e58edf073f0e7c497c75712ae2be45998b3f18c63412255c2450b5a0c1410480230be612ac2f38feb123a224e131818b07691f2647e873512f21ae47c6865983de3af2255c2450b5a082432c84ab04121a0e4b788fd12f224bc4e146598d26091426785ad060a082401189c10cb2047c25b84e1123a062c7078298896f12dc30546598eae37ec52944ab83722bc425588908b5b1a4c12285f3104a40ca175c48f085d091618085f3048a0c0417544ab9c5633745a142eb89560bfc4a681b915e2165466e82830cc6197433386bf0cb219cc37b850b0a2213ac2d385ad068217d424089830d061e7417584dd07aa0b243e442eb8f3a13640cf8b3714ae287c17588e48d07224c57d88e3059601740f6868293072bc448a88910b02158c7d8494d89560bfc47e81b712f2267c442896f00ba24bc4e1879d129a137416489c503de39c24a6c88512f2067c4dd8137138a072c09081ef19d124be76b86b9116319a447f4893943e2e4c5a1489192161c7c4ad480184ea13b424244ab86020bfc34984ab12ae1d5c57c88e11002318c44844ab8d2616042b1845f12ae1d5c57c88e100ba12ac5ac8a43059112ae50d81ab09562cf2253c9f513822cfc50d8b3d16662c94400827109e2129a448c05d1c6d1216242840d1da91cbe32f88fe805700ac39789830012003473188910b8a004470b4891877e2e5c1cd486f8be61512400c7571382246450d47fd94521b0a3d5c59f02351e9e1a3806c8f472b9c61e474b9f4a189a371c05500b21312349c53d043b1b8c349821d0be61d2c7f984a105ca23e4606474b8d26221c3a5477381f6389a3a5c74b0d26082410e85f311f217cc3068e4113462a4c51781b50ba637123a5c14b197e13d42b285eb0b9a0c341c285810ab2182c1838e61201a34447b146938d261b8e10e82d48d271a4c10e85f31cde125481846b7805e320a349c14b043a17cc3068e6f1c8222b454980d70ba63c8c1838a2e8d031e8c26e8d748b533e8465f881506e513f62068f2689131724091c1230ab111fe22c8bd481bf170c06f8f6c87af170c7ff43a188260d54400837386ba0d543d5432f818a0f5a076c0ed1cc5059e0b380210b8e0dcc23f421f85f2319210ec3010297052c3fe82c30297052c443821d057e0bec27e821d043e17340a5856b19260e8417d8209041a25bc50f89ff1432242c77389d4843b052c2b28cbf09ea122419789730dc607ec10e44898296133c688832f8912052a10eccbf043a0cba124c3030415087e0a58887029617cc17d821f04920afc27ecef508530c0c71f42498a7a0bec0ec856b197e13d410e897305ba34744b88249065d087e2e6814b091215ac64982090a7a087c27e8429124a21d432e86731df216460f780648853175c2fa83b10dda250c4ac89510852245227ec14b0912087c4ad8d8b076112262b585cd197e08746498c148853103c534421f8296221c2f98a85029615ac2e68c930bae17d4376869f1352267c4cb83451a6108762b2811b197e15942e68c930b022fd404a82ff0b21052e10e87fd02950876161814b8296087c50382bf043a052c29e821f091210a42f98db310ea06d4331864b1dee07a2255c1d118dd122615f8489043b14f40a582fb04ce076410e4489885214f40a5821f163217d43768dc310ea250a214c14b1352087e10f814b09122a0210fc14b0a7a) (ReplayFast.packedGroup 6 0xaf2547c47d08e9031628980c48b6712842698a8e818f039c07180c7088511ae28e81e088c711ac23185b2978f399434b4bc3962a222a5acc75901e91b764a680c30db9116e241845a8597171417882ca93230b847f748838f1e1604364442d8d4a10b20cbc0ad032d08fe4a6823f1035200e23a8477083e38c23dcc0a51635108e7c48883084626421c1c0dd0f71077e0ef8c02858b26940da893c847f0ad4160880284570fbc16241e583ca315a0b2c00b045502a65e18bc707062f22028cbef17d501065f08bbf1812303c6058bf1008201440b280a9047e37724f3c4a111f232e24e5c9e71205234e0dc88d292c3234c4e581b91205234e4e589608df307f4104462389a6188a33cc27103a21be443a42b383a20acc43a825b1ef10a166e1869f0509082e278867904ce09c418288ff117e197c2d281b316b2082a33cc2710cf223fc2bb865f0d9216c60d9820a850b0a142d888d297bf096c0da8c4097b314fc0364b9f97b62e6e5ec838317a92e664a682e50e052e5e0df81bd004124fe4a6893e96ff325c2614989815a0112491c53d1cf523ce4798989036a248a4fdc7f115251ea62998b9683c3078468e46378bbe18da13ec03900661ffa087c4d31cda09f469b8419021d19b6386806c87c73fcc0e1422d996219b20e2c1a10f52158c1168d97038a1454661858105fe15642678dcd1f8a0e6c39d8a64838b06846cb8e87045a1ea437281c5001a00d401889fb02ae0f8c7e2879687c7158c2c083e30b4920a639d85828ff7330c0e1447188e21b6a3d4c2091e010efe70b85c5077d04b60968c930b760bda233c4671b091dae3fd81ef105116862d0823883e3396c0f8463782f2320216fc76b05bd11662a1806c88a7331c0d241df8f5218dc0ef845908a62e7231bcbd508a62e6a084cef30c6e042408b8b988c6f18dc5bf47a98f52114c5cf41118222300a5ebc1fb046d2e9e0818c97001200741b14b979f961a5a51ac59b14692e4e5b3860a96d71f443704b6793ba2d223f4c7e90fb92d662b7804f0b4608e259bc00918412c56044808706212bf62a182e295f30224733483394fe17dc7dd46158c2a111a3d4c4591a150cde19b83788087010c603421b8db2038c45b821a86573a2c757860a83032d8424f81810db20de46a2418196c2127c0c88cf510662cac0c087a90fe10876195821c95d30fb41bd8eaf18f529ae53588468287050c672814318c23282573c79b0471297e52f851e8ee717c445b877300412b462b984f9037a147a55dc6d9186d2a165408994921324244b24183899a060a497c5f1125d06162f585cd0a260612541c5cb19292a061678ef0897317342f58581070a182c3d0830f060e3d7c1fa84b909d129ae16689a494d310542e780a10649037e28980de82731054265856509ea1ab409c902b116d297e01d8a5e945328a40eb4a3f8eb21902514ccc7199910ce1a9835b116d06161ae843306aa06123dcc7b90a2127d61808e408e6b1cd40f789ef8d7219cc03249e79296037443f4995938e20b6166886485a70b4c402c2cd058e20b2169c98505a62012395c72b0e4d260e03780b8870f0db45d983870d4525fe0dc81b711f52536180821984320b4c16388068433261c166882e83cb2d946518219196d07860f09013179507860f281e117bd1fbe0db81b90fdd0cde36c833692930484702492f84f63c3a489cb671b3a0402480c6d90d5d232e11a82390342087a449c6bb1d0521f62488cda8a4b0d2429243639cb20d8c223483f8906357a292c36d0bb2364466f86a309b21b2c292860a901714041f2479f8a0e2ba41a6879e90033aec62643d989a2312c1ec47a7872206ba292c5770a491dc60e1874685af0b5c167880a8e330c3c3ac465186920d1c535428f8b022994305817d0eb1062606182be825304a417b40c3919e030a074c4e11e39030e0a680c30b9e395414740c3829a0a3c3b882ff01d215d46cc84d516aa01d40c4818b090a247203ac4d50aea0bfc6cc8d6700ea3a140ad80c316622dac3048de881d3194418e80e88ca31c643288d1681d313542ba80751d0a056c06180e88ee3053414784d50be6141c0e182e10ee2180c3ab8b5c8ee315b4147466d8b0a2aca074cefd01d2002c3ff4585803e382a147c14d0be6141c105853b19620bfc18183050b0a0a3c2b78267154624e4328c1a118c916164128ba68a77070c10544858ace16147ca414d919e0532191c1ed1a0d0b462c089f90ca62324188414d829a0afa013cc990b02009c1918b6a829b05341b382d0829b0bfc0a684850e3e12140a68899140e13bc06e83fa890b14ec168814d09de151c4b785d70ec226a44bc8f8d090a19b44da453b829a14ec328871f121519465788e2a8a77053401184ef05a2141c4b785d711fa26a44bc81ef1f1a12144da878f0d9215dc3ab8944829b0b440a6857503ea0bfc0a686510a760b443a08b1111ca295c2b08b290cdb1e3c76f8087119519460a689c50a772a9c168414d85a20d9c0a643af90fa10bc4a4414d85fe0ebc328814d0a0e2c44175806c829b008c16885070cda175c3d3853b0b021b243c782c918da10bc2fa8913029a1bb229dc2710bae008c2b68f8b11d606ec376866319ba17d435f850b09d6160416586c90ee21e3c29d899518891e9e01382d08cdb008c16885810d921e3c4f7842f140d)) (q (ReplayFast.packedGroup 6 0x341ae8b690f9632fc755875101360e6a0e7c1bb0cb105a62f485cf10da052e7d28396823b16cc0c840bb836a382438240ab92f200f601e894d056a275201ec61314b2047477c8a3d09e629542e985f50dd61aa4379868b0c961bb434f82c3050e1de43bd803d149e10ac1b6845b1b260f141a1834b017605a40f4838903d608f40e783e1015500f630984f314aa052c3098a59023a3be416182870efa25e421788a5061e3b7c186809d007a124c413403d807a15ac08e8287147a1df41a08345148e1d6425642c383660b0c01e82410d26150c52c42c3914a197c08e82871df210bc4bc411d807a184c52c8979023a06cc0da869311ea245208ec9790c26296408e82c3129a13cc52a85d30bea1bb46e1803d0516209c06b8887114913ce29e803c8587184c52c811d007a27542eb82c30bea1bb46e1885d14aa13cc3f681b3123225e242ec6130297052c4bc411d823a197e52c86138a8600f208eca3d092a209a01ec03d0c26296201ec65f023a00f2319c287069221f208ec97914a621744a685410372209c52a811d0d763e2c699850d122a036c1a0886b050d0476529885d0a82295441389790372179424082d9129a18cc44986e9114a035c145811d0cc605fc35f87171dae2452449ca5310ba209c4bc81b9129a295c76986c30cce0a2c06b8e51114900f62a08a3d14a625e432f885d129a28bc52a84ed0372209c37b8915150622947f880d71efa0d2469982870c66134401e811d0916293a435c0d501ae024c6b388a48def06e412d8f8b15b9197e3098a59147a294c523834712f2197c37b8301145e25340dc85110d861934333828b104e036c0f5828704b6134c43546f7947a294c52386f712f1197e51e8a53148e25e432f86f793aa0ca61a381b9065216b232fc8a5147a294c523834712f225340dc85110d86199c14580d7104d184e52988cd0c1a0c04517414b912629644ea81d10bae0ad457880c314a62c14309865f0dee06cc2fa814b0902273477c49438cd21ae2466c0c3179921764bc818914b2150442e8a54912728bc3068a5890d73e8c48a485d93aa2bc415a8cec901306e444947fb85ca2b7a3f7c30107951fb671286928fa704bc550476b9eaa1a62063c887018d18be18d8d70821f082408740c78b9e3294240844b0886031c2e1856b0f7907e643581f90c5e1dac63f470185b61cba19bc337032221c42fc8cf28dc70c04061467b8b2e1a5a320c017000e31740e0462f90ba21aa2ddc51d067e2e5a2bdc00f1af5130650489ad10ea251a25eca4515c624dc4ce83e989e234b2162c2c51a250e5627b851e871f0fa4291857a83f3211c7ad87ec80d302240438069147d04be09784cd0ff607e2167c5cd0fa507e62668cc303f105065df8bb116e6301c0a082ce83fb1fbc40441f9899a15b4097862f0c060bfc1838a7b05ba2d744b0860d11e504be2b684cd072a07f40978cc30c062b3c5a8838f047208cc03781f90e021d642d2438f83fa15b4266860319862b3c0978395071e07e41138b58871f2d442dd8acf0ada08d403787850b4a101442941fd872a15b426684bd071e130430185bb16a205f417b888b00de101c0fe44c1872a0e3c25e80590ada09fc0be82f7111620d40378239099a330c30c4395899a1b8c1ca84cd0ada2e542604395872a00120fec56d046a08e432081fd0cf5034e7a48c9701a5230e160880681b3036406b89689097090434947fd8aee25123d8c5f9173d1e362cb8719861a15b438c85a48ea70b84397c1d10df70ccc5f046b18ada169436484051239193e69385248c8f150c3d242cf91ba0db446141c9802e015c0038059039215a42af42bb92f62a3a143c1531351082e3a98c1082a7004c15d8b0c80270a1c105801314fa150458783072002292a009c1b9050e2534009894304160be452582730b2a2c442b4854104160a1c009894305b2099c0a982331d860782143ca0713520ad41388287161e0aec6768b0c8577150c10542878a82082a0a9cb0f0416054c19089a905620b6450385db1dee09c437d4153850e373c425894d04160b642f2801312860be452585cb093626a44978e031d2e19745c3867301ae019446681ed0ade054a143cb0f140e13fc2ed8ef710960b045f089a904e207a414386471af219a451d8bea8417004c4a1820b059e080415d838516190aee15d8b1301862d3a167cb4f1496082c58982bb01862c3450389a9057209c40098943154e14f43498b0f03661cba105cb130576281c4d482b90026250c3d88b11057e062458685cd0ae61e34525853d04162c3a15dc301169d004e0098a7d05760bfc18085630b02292c5038275059e150c27a8b13058626a4753865d0ce63ec2167c01314fa0c045038211161a030c5898541161e26a43fe86b085772c4415d8b13135206d4167864f0cb309cc70186590cb9193e0098a7d05fe292a15dcb11002629f44d48543161a1c7c50382f90e6a292a009c313169e096c3278a07057608442a18541161a2c3c77b81b700261ac2327cbef129a084432789a904e61c1433186bf0a82150c3588b0e97df0c1c5254b7f81a233145bf40cd88e60332404c7f7036a202254bca7b152e2d1c4ae8a5917be271a3e1c1db0bce1f0a1bec37d1f4a37222f7c5ef0f8523564e382b5144113962728e4885af2d1416b884f11aa32e215ec0150036) (ReplayFast.packedGroup 6 0x376407f841f08ea0c6c1d6813a82a308bc6b882ff0a86188c1af85e308ee3ccc1bd831b0e023a5c0a847018c0231441d6c6091f5216920a8c5210bca0544199860908fe044460188390e02148c397437b863235c2117c52100f6178c087c125014a182a078c0a50452025203dc5e30a8617942e5841d1326161419c88511f4a01ec30080f104120bc477a40f19cf6172c660407b8b96194c7d1820880331484078810f01e200342f28521003e076400c8ac31ca20dec757877507da022c4f680951826215403d81d1075a27f2087cd710bca394456185cb0efe194c6618fa3045e0d7c08785f704121daa3bfc5e5003e076426988551fca1df653f85430b46161460140f18a42394456183790d32133c2a18d710a42394456183790d32134c42a85e50b962e9453f85f715f23d1c514872f03a230645d580f114251a662e5865319863e8c117835f0d32043a117c22f14fd1dee6b8831b0632300c30c8e971baa04223bcc6191d2d1db62f283328ec30fb4609475383a20ad45f0472f97c62faa384cc350e0330741c08c2483bb0de41bd801f03b9115e2268379175630cc22b8c228df7211c4d28af713b229222bfc5450afe30120a7c56f04ce1c5c46581f5029d1ba643d806c8dbf381c055411992020462319c8bf013a091c2d245fb816a04221b8c2c118ea04341b842c197022e120b1cbe903c6302a079c2c103a217e45f0405f88263f6a016cbeb18322e445d58b79005a058c079805f03a21fc214ec29d189117862cc8247178d154e2b780891c9609842c58ab6894b1c044f9834d113212944ff84d1103e035c14586630d7e3b4c50f8fc312163b5c38444a5868e14443618667069a226438086fb05150d36397834d1d8e17ec50885e1143a12945bb828715ca27ca1a6c55313fe1b7c143834d0a221b0435289f30c66207a36fc2b10dbe154c4ff88c5068e27ca2a9c72f0b96154c57884a5143a17842fd82b10b2a1ba450f44a595e21294397c9f30e02120440f872f0e02141c24d85f907c62f423a8c56f03851cbe24b8733050d1c262a08a1c8e030b3440f46fb81ae207a36fcb7701551b4648680c3121d139604580910b1e1392354c27116a51a3600b800703811a2e53a839c8cfb3b7c2ce465f89da16b40dc875e83e3172c5cf81f11065196606e842d83720a2c7be842d0cc914962488286818b00dc36c80e3018a1a62241c4830a4916e60d98692867b16e419e464f8fa61eb215ec0090579192e64c88828c7f0b1c5ef462d8ad22f5a309c4fb10150f5e2de83d68bff04bc2ff45ed816a2d220bdc6dd05a903a626680e8819b05ec06641678bda059a2d9c41d187d0f5e2db83d68733158c1cc454f81ba04845a544f38b2e2e4a25fc91110e624dc4928e2112590b6616c8dca892b29b4510424b8a8614f4125899514421d4c5a242b785d60a1a125c8cf0be6099c24482e10a7a0ccc37d8d11097e287456a88610bae12540f0881317ce147437684a1087a16cc6e182b7049512fe4a085f303c2074428e89f3092a2f9c250843d0b662e1c06b889889130e1c17389c7150a0e244b780c305c2270429e872f13850e2617389f4866f10ec1af42e7870e0b9c1c482ff01550b9e2a089c3132e150c4e089b505ce0cdc797899e871307341c3856f0ec215044e18997060225bc2a189c104ce201c1608389138a12fc2bb80950d623e6c1ff899f0efe26ea1c4c387039a2a9c4cf88ff12863c421c3ce4100fe15044e142e7850e0d244da8d27070d01fe4cb8e4100fe177c17389b5071227043278f2f050d0e262a18e4085cf39041c48e4100fe07347978a8305ce0a1c1a489bb081e1d842ef8fa305da27141a8876c85db3b7c2c089f9119220d4147407f9c82177c2e581cd0ade1d844cf807f0b02150c34b8997138205f427687450d7219cc19b89b50a1e3e6c7d1883513761b34091855114ca07b405586e11f520bb411c81210c3208b46288884866f13b43a286c10d1a0d1c1b68fe3100d01fe03f896f0a420864380407f9c82150c4e2899f1c82270419b82871bbe26ec4cb8287039a15bc79e880706a201fc44243379c8225342908987039a3fcc43889970322122434084cb082a26d4384836d066d12264e2899f137629dc1c68bc488b7173427a858109110f161878834839b01744e3854313820f144e188fd1dae1b0c326875708b607344c3825b03d507361e2805d138e150c22d89c1138623f431684f304ae0f1402e89c70a86070c4e181cd03a225bc16c81e089e701744e3854313820f144e188fd1dae1b0c326875703d6116e4a688c312dd0f1602e8541138d0e262a189c080bb0f141c4805d1c460e1417f81ef08571a4c177c3031d5507be2e68581070a330c3d08c69077a29947568cbe80bb17cc720805d138a2a041e2888508b6270c2e985f311fa0bfc0f786ed0bea120474f8a0a83df1b4433a84f10ba602ac1808f8d03de0bbc36f854f023e0484205838b0c7e26ea02ec8fd138a2a041e288850be6267c3498e7700ba390456082ff01563c0445e43c58be610ac2498e4106020f12249c385038a212a215c5f30855116e2f9853d085727041a580c31c810f1647e8209015606244e0896f138a0f1429e89c2878b17342eb84f10ad609044438c93133e0a1c4bb89ba871327040a6834b8be627d21a1c94d018619f2161c4f50aca))) (q (q (ReplayFast.packedGroup 6 0x31c72880d106ce000c22685e510aa1b942a080d71966017c427842306da074468d81dd1a01035e0da87db1721031e2a180d7000611340c185cb06ce35c42fb84530b0a227c0e38031018e161444f8cb11f2201b458d86b081af15d456981831ca203441b38003089a17942e580d7198a177c4ee80d904ce03be00181df1f56247206ccb091939035e06b853f000611346b885e51e8e2bcc199831903bd035e001844d1ae217942e580d70bbe3d1c17f88430d2e0c64199858f06fa077a06bcd710562179434b83190a660b043d2805f101a06e47ba40d186ce394407340c79afa35a41e940a78a82076203dc5231a9d014620988af018e11ea001c541000500961af83650066379200cc109063e0dc2001c0190bca014400180d50eda009403d80a71c72213c211805f03a2304c087872e814f147401c8fd3038501ee01280d5006201ec28e85850af901ee012816d0eda03542f28e39109e108c02f81d1182602c402283c91cad017e7cc80d9112a036c4404025804a099c05380d50bc6179402f807b1d1e38e45d6808701fe031e06580d680f7017c3b680a718061794427842300f63e6424880d9112901ee07785e31ae2300c15885cb03a2176c0cb8bbd022e37544038295083e032c335866f0b92202436584eb0f4a14a4289836b0e5d017e6b885e301aa01ec42785e50eda0dc44038f970bb609c40e882b1052e19ac4048646804b35c4053876d01aa17940128c0301e21f6c063837100bd031e15880d1018e2ef2078ce391a5e1c42063c84f018e1f6a068c5fd001238c2063c0d101de045c40381b5175e04fc3ee85db0cf100966b8805b01aa17942e58257063e02bc03e8077004a34bc4278423018e04840278a7e818f035469787db02120b7c0fe871d0f49029e6b883191dd21db406a85e30bca029c03d83710fb6017e403805f0cc621d47cb40a78b9617946b885e30eda029c17f80d501e2375400d801d083e035c103820d0fb6108c04d8c0306ee172423f84f507021e943088bdc814f178c6b885e5014e034406380f11baa03542f180d716da1f6a06bc41f003a002406b8e3881e3171c0658fa5022222ba063d02f05ed029e06a85e31ae20ac403d87db18e2084c0868807018e02ac078826f014e1c12078c5e30b960bf417b85b307ca172420d8d5a818f3a9c053c66300bf1afc02f407b882632b471c405f909e3b5c32340038bca0ccc02885e3003217942e5807b018e000c078816d00be22bc23d80cb014d017e2f185cb0b8e107c209813b1ae2395c6ea85e50bc6017c23b8fa90ede20e4717810881e3000c2f285e300be0b0405782670a86168c0128c00800735c418c85e50bc6017c2e582c1000608a40a4847708ea171c07841498bc6179402f822f06a218d4457818d097605221a8c5e30a2a17944c985cb18ba28e45cb422f82da17940e18619046a063475981488453178c2f28d6d100505b628d87508293042439287e881e3172c2f185e51ae2029c20f8dd4814f029c457400380be0b04043800301fe107c06580a7814e1862001c08705822d9423d85c70836104c6ad813b000620e407887e8800717ec5c48b8b1722000c5c7413b8a3a3a8a078c76f016a1c92063c0510bc600642f280c70db2039c1bb812508262fe2063c0c71ae204ec0a4801d01e105266ea8d708277375431a831905810486004800d022338ec07f40c79ae2031c18d8108821f08a42a18584818f35c42f2801900f61fa4028873f0bc60ac42e582ff1cf6031c02d8fdd045230bc1e98816818f201c0558e070cca18e47ee812520120524090885b03a2207203dc0510bc600642f2807b1706017e02f80e680f701ec1bb812501322e0c0738dd91e9d01ee36c8b8280a317945618b2700f6206c0e8833300a21dd43b040518bca01ec40d8b2703a20ccc561872f1ae20ac403d88070032179440d80510d6a198c35f8b2703a20d042868857066635c40878b8301ce1104063410f8b9632d407385f706ae0312028c07b00321f8440380d501ba212402883790eea30da028cd71003201ec59385e510360744028831b021d01462f28ac306660142087cac30fc2035440380dd10921794087871b078e1cbc6338af903b5043e3f080d5100e037442481751cda04d46ad8009003a150c1b140d78daa144c1b1407b964e00642f2810f01ae074406a85e5022207640ed801b020601ea088cbeb022e04345dd816d1739035e4b580d7112d043e59380191ae2179408786d906f205940ec811103a22842088c16501ce2b0c2e5872f0bee34d40628bcb091227346f3410f8b9617dc50881d11706076c7a9807b9782042200cc5e50032150403d89b7142a39445778ac30a860ca4596407b803239442a0807b0bc6043c6b883190a82044411782ff027504462f1854100f611ec799847708360eb417f854100f60f946b8854307e6070c2f2833306320c6c3118b311b0e18043048c03022215641a880ab10ce21a439a87f887e735c418c831b0a86188c2f1854100f603c47d182ff02763ccc23b870102aa3a5c77443ad88360fcc79c847686e30dc4601415184e2176c33486c5144a0a6c294840b01de3f5200cc5211ca200642f1807b021e0544290807b0d321162117c5cb0ca6150c2f185e5131e03fc20f80cb1b4505466b882ff045e054418c813b8bca35c430085e3131e) (ReplayFast.packedGroup 6 0x44600a827904f615a40878ad300421abc2d485c50826173c73186151eda125c08882ab02ce1512090c6fb118d044613b8c4d04f609e456980210b8a119469c8d8d0be22e8a087c0150b8a043c7d081c8821f005408780430221045e381810b1071044613c81c6821f005413c827b06e6071a086c283091100762e7868e802b005424b801c802b00543b2850109ea140c2b48e39021a03ec07e8f9315a6008401982390a1e20d2086c6130ec900766168f7f0ec900563b28c2d002a125c7bf4015803a17c43b2801509ea15a44a684130b9e08b45699027006e03847d380eb1b961a2430940eb8e8e03060c882e5011f03645df401d802a17c43b284f50ad2104c2e7822d15a6409c0178ee8802b0c043b284f501f609ec00e8009002a006c20985cf0be2023c24b8f3306c63afc060408f8012005400e80fb0826173c2f880eb05ca023c497852f0bdd03fe4078ca681d703ec13d801b0be21fea06cc83b10c9035e1c380c79c0602aa04fc4dd0c7a3caa020c0d31dbe17ac0208043013e23bc06384dd1e560c1c31e40c78086034c063853d061e0c3476f851d01ae344445984d7030a0e8206bc3010086034c28e869301a6010c04f8543016f0c1c54b409f9dbe358c3e28c268087150c020830d0a7a0134021830101ad01360eb80bf16bd010e18380c701a60104021804d0cfa02dc2f5809f01f637542cb85cd0c1611cc2e480b58a2a078204fc0c701a6010402185eb009a0c040cd82ae809b0e1433e80b5016202dc2b585eb0b9a25342e385c504f6147c2a1859706023e6c598829f055a3b4419f85bb1566055c3b1810b0fbe07e2021c67d016a02dc04f853d0ad60c342f585cd129a3b0c06c854709ea0c1c40a8d6308b616040918b31053e0ab45f0894d17ee010c11e8bb102c2301c608804d071d03662288ad1060e3192020c0c70cfa14f42b58edf0bd6173439f83771246007c00684f710a2147c0e080410b2e029c2ac87388083031c29e8edf06ee007c006856b0e7e13dc28f81c11a2217ac2e6885104ee0c3c41a81b3061a075c20e801d01a6248c33e894d0b4a29941278f350f3601ac0998ecd09ae036414f82ad0436042c60780ab100e2efc5c38bf71bf6058c09f83e1008103661bb8e8d1575034e063867d0a7a15ac187830d1dbe1d64069873f06ee39ec00f800d09ee0f4c28f806f0381034e180830d018e0c3c3ac80d30b9a150c29580d7973240c2069c24101a60c1c0f740d3818e0c3418787590ad63b7c06c8543018e0c3c18380d31dbe17344a6834106b60d5c28e8513086634643ae80eb026a03bc06b80ff0f5e1c9447340ff8396203c0f240d7922e21fc481894b1b663882069c0d7018e0c3418787591dbe17ac2e6894d01a620d42cc82431f36182c2bd83d306b6147428984330d66397c4d7846101ef0a8c38640d381ae031c186830f0eb23b7c06983570a3a313c4a680f710f203fc0da834a81ff2f446bc8b9e81ef253415b834a81af150c063830d061e1d6433e853d0ad63b7c2f585cd129a035c059828f0b4a034c2bb834106b60d5c28e8513189e346407583071ac203c41a5894d097e108c0f240f1897a2d1206bc30703de035a077c835189d035e063830d061e1d642b58edf01ae03667e383d301a620d400740d78b9a031c186830f0eb20e9433e809f1dbe11342f5835b06ae144c2198d190eba1f04075813511762dbc0a183df08061a6c343832718d6338c62f8c9e81a715ac18685eb0b9a3f1c1e98627001e09dc2e08234818f150c180878680b30164029816b0e061e42053c5a31181017e272891c805b030c3f940198f4a06dc3ed40038a82150c022805f06be011402f8003089a179405380c710aa2be41f681db0032034c0e18fa30ef6070c10880450c323a5c2f2805f15f2076c001844d1a76215422b85ed07de13a47d48bc9099e00b2069c5e50006113402f80a7018e0fb457c81db0b46077a00cc003089a35c402288551c3a16143be80191071031e69d8104814f35c42fb8003089a01b41958a7e808b35c418d8541008a134c2e58653018e01140538c3b1a6e038437389ed0bca0ccc62986f9018e01140538c3b1a6e038437389ed0bca0ccc629811b082e16fc001844d09a6034c0e5822507ba077a053c045014e146408d40a78bca035c02f8e5b014d035e2a080c7008a1794001844d09a6034c3ba87ab03bd031e063804501a3146c08d40c787c60116068805f008a00e423740118022068a022c5430bca000c22680d1008a1b5c5d380c6808b2aec02288390f721a5a068c045000611346b885e50b96177c34b82ff1e8e0c6429981df1f5614c41be404580be000c22685e50b96034426588b5008a035c19985370f862f6421b8b6714fd011606884cb1ae2000c22689dd116a0c646b8805f008a06cc2e58d6d000611342f28cc505620bfc320822b123a0a9c1fc8109100e02ac1398e030cba19cc17481ed1e6a070c28e8a7f1071035e6b880d10006113426589dd0bbe1794662837b05fe1c2c07740d18b9607cc001844d01a2105445a84170bca035c32181d501b2059422540d781a2105c20c80f11f46035a078c003089a03dc2f28cc503bd0366001844d0bca331402f80f703be0ccc29f83031cb6075206bc1c31c32147422540d1888a110c02f85cb0bbe031202fc05f0911031e317810880bf)) (q (ReplayFast.packedGroup 6 0x5a47f787170076135c721843114ca11b20c6ce83031a0d1c57a418d9d4a3a0c59d407f850e01fc2a08b3480ff01fc56488590692177c0c284810e5506160018e9c82e312446b9416d81921cca0b4c5f90005059e6688a6082cb05f43ce4163992221920b0c6190269036e06d828482b3155c1e941578aca1e842588602829f13842718262829713840b84149967a074450d413d942e1d4c4dc413b9642283c3a989b282670ad450240ff81ce064406c80fe8247406c6a2400589620012090c00f0c9d044644e8550821f160476f8d6313f21b342a88bc281bb17cc1a140138dc6062424481bb0be60d0c009860d115a03742b183070156380c139865d19ba19cc549832305d10376244821104122a540e780aa80270844283813d029a253430684890eae070c7c587470dda03f4240810f02222a544ef84ef07f6035406e8d2f00250446244894d060e17fc0558e011515043e09e8301029903f64a685f51552169c3af40fb8b9e128447c8b6281c31d1c09040cb860a099c2b78ac681930b3424440678dbe122202fc05f0246019a02fc067002a00ac2e782d1008b173c00a80670056052c022856909ca152c0c3839b1ed6017c161854480bf173c00a80670056052c2728569030e152c1cd8e7300ce173c2b486030066017c2a58187003e139401585e9002a104c1cd80211ed6032420985cf0c12155406581688193099404487a1038e310c0588a648067001c019402b80ce152c03385690236019c69180150056154462a839e8057173c2f4841300ce00ac0d280c909963d0c25186548193019c10085690bd2143c366830b0c12032415d83be818317741194045892e35c4022801505b5019e00a8047092e011454e4047802a104c2f48047057e23d47f985cf05c2019a023cff3002a0b8402388f50bd2104c2e7806785fe235c01dc56f0075012e2b78edf106a08e2023c01501b206441718a7b177d00ee13389090e2d00be70a8238803f007c0174033802e3e84052402f8ad2140c0ff803a803b180462686010ffe083c0448bac802b012c033802f003a0054209876501c200cc01c8035008e00c471c860101820b9479484690f3900ce20985cf006617c411d806681c3007458340678ade2b4c0338237046602bc33e4067802a17c420985cf00b30c1c46b404b806600bc2a24033803a1d94025803309f200bc00a82e5043e3bd2025c01d160500ce00e876509ee104c167802f002a17c44a685cf1c4e03ec68884d109a600cc5cb804b029e03aa025c01d0eca13e420982cf005e13dc2e7894d0be2389c07d8d1109a200cc3b98b9706e6134c07e8573043a297c033818f01c100ce2b980070106024456986570812145c02c402f806615cc0178497003a104c3b282cf0a2e2b4c1d040339f4600bc24b801d002a17c420985cf0c0213442698dcb0eca0cc4019850509b6002c40040338a6a14b415e8dd4805f125c00e801508263ae471c8dcb0eca2aec0178fcf0d1214b2017c2cf0d120f9200ec041003a00cc017827b04f209dc00a8413092e043c6238e38803b00cc7f9801c806700bc13d827904ee00540258032803b09e400a8413003a071c65880470c0201c613c82770cfa319413483aa803b09dc00a802f04f2104c00e84490ade1ada00ec94d04ee00543a3801d04f218043ff8071044602bc07083b105c903865df871701b101c6300827904ee00542f884130b9e0eac236824f1dfd012e26885751e2e04cc025802101c60cd43104033805e007413d827904ee171400a841309a215d478b8133009600840718d39017a0e4c088402f8b9e15bc146856f030e00bc13c827b0066014c010832d003a104c088807109a60562038c56f005e09e413d803300a6008419683730826173c1e387150be2253423d82a10cd900ce00a827704f2370428e8279002a09dc6e081c7005f09e413b8015007200cc6e0401d802a09dc13c801d0266043c24b85c516d215bc13e802f1b8200d408e826701c100be017806700e204745e085c1076104ce209857500e60d6401a87fe821f104c1d4860109a609f471c8d890d6d00762b7801d0236064200ec8f504f209dc00a801d0ade046c5e085c1038e3132070c27904ee00542f884130b9e046c1d58bc108d900762e28573003a09ec1b9851f11ea40544c480150183099c465401d8e820072052c601006f071c569401d93ca37f200ac037002a09ec2b4801d0236038a01bc01d0ad2173c01b8035005e029426885a107b5029600a80a5053e372a052c01d006a03843a3894d005e3ba4060401d8ad2061c00e8569002a1714209810f06b211f42ac800d0149007600a810f0b8a2da42098359001a15a409d81330076007411087970b060e6a00ec569002a1714087800d08260d64099813b0e8e0074033803315b2050c2ac8d5d129a0a7c3814143929a3ce47e2844f05421c0a01dc55b111a157a00ec413021e0d6400a8747027615a43168239003a00ec00385f1129a104c21d8ad90e5a11ec07e82a10c761c32099c569030d048e2b4811a821f15a408d810e822309ec13b83c1161619c2087c01504f209ec2b4810f15a60084088832d0276171445c85590d5e1d1c099819115b20364091413b8be2104c24b8ff91b9504ce00a827904f6043c08888b90b520b643cb41238ad2048c2cd89308247173c6cf843b0151) (ReplayFast.packedGroup 6 0x2d2072c00f014216f4305857b060a003418080230a860c0c29e804d0ad6046c1ee89dd154608ac18c8d950a2a117c3498b4500fa05ac1628be081430c040058009050200342a1856b023614f400787bd09560de40008103019a16945b380a10c1503362d1831d063204fc5408116814316fc034c49f088d006e0e68dc50155003e27a838500d20bfc00782ef17fd003e2c0806905fe0c042b580cd0236150c613800f070a17341ae83571e7610ac6cb801b035a040c75980a11df60674303861e81430c7418c8603088204fa034c0cd00d20d5c5f24069819a309c007838509ea3e845ff88291c2600d4050839b03de13441ac820300d216fc136828e819b150c1c284f501ca04945ff8a7b038a3f7c0668122824b0394613800f0b020e1427a8fa10b9a04942f4804113f23cec126831106b6081451b412581ca150c25c829114f60b7453c8c0c81cb309c1c28fa105fe051465f812514ca09ac5da878f0016006c17d80e5024505161c28fa1038a05747ef812385220e1427a812305fe05145ff81a11b2d05162a18291184e048c17f83850a7a15ac2e68c29024a29945da829305f504961db8af906c2081a091c4b90b02150c16e83850a7a355c53d8be1184e3d440928b4514f2048a092c543092629e41c2853d0972355c6138f510b0217cc16a82dd17c235146a6852305ad0336613800f1f4214f42c0838509ea15ac2e685e9008227e479d860b049a1d64325812507a20a3c16e82f11b5e12ac72f8603028a03341de811682cf373431a842481fb25343068301061a12240b380411dbe0c3c54880131242017c143816901fa10bc0d988b3115905a630680411522004c490805f1991059e4a683010c1a2a1c2ea8d550be902265a785e904221edc3c7808904d6059c17f85811ac60a3c2b18a6515d6290c0cf8abf035e0ffc2e68b4507161cdc58b416793622c7417f8a4d02ce19dc330830110ea28320b3c591136105763c7826b011217a417f85811ac60a3c7558486828b1734197413f8216219209ec49f002a128209dc48902ba02aa099c569099e324c6d685b7204a182a064c13d1689031629083330279026e0da8b2280fb2a040648807105a150c15a82cd129a208449f81b900da0ad4166894d094a253417f881104e60ac42a08823079635c424085df10320d242418289047e266c3ee403b8a0e00ec0e1854112fe026c03e803b13922b2409980c5027620145e8413b946a1ec2062c09b018a2bcc09d85f917b504ee6b88465148104ce04d825700fa26fc4c28e830d8619346a8896d129a07aa062c09b00fa00ec5648507090235c42a085a303862e6c05c829f05b5026e03e803b0a0e1504062898511f6026c4b6894d12fe26f4361825b0c9a07aa04dc03b12fe00ec06288fb00fa2614284809a818b04cc01d897f0136031474186c30cce141c0e1807d05a60b6c4758d0904b62782099c03b12fe026c0628e830d86199c4a68e0300fa1bdc1838a2c818b00ec4a840b98bbe172c14e8af2813715044df807d00762a344a982c70ded01fe0dd888e80fb0c145648541007625fc1808333018a298404d85891dbe29d417f8169027606342cf81af01721b0436186a50cce2ecc03e83670982269c3a98a0480fb00ec18080c514c2172c0c681690b3e180c76f8541066604ec564897f05fe026c2c48a75035e02e436086a51766059c1f7807f0a0e070c001807d023604fc09989a680fb04dc03e84d711be10f40a2418d82d201fc19040c5800617e403f808b01060a6205cced316763b5c4aa407f8a8200ec28381c306020ccc0b4831d03c100ee2ef856f007602e41338741154e1ac42c4858b060a01fc551879b1d2600bc21440b980762a0c05c88de81532efc2fc80a8817300ec7978ac904320a1c1a486590911029e53f80978bf21c0a02cca830bbe016403f88350ade172c0448633049a013c11a407f906a1d644c1809c80b320d42b78d6f0f361d6414783670472161444f8fc68077025c02c82ff0075016603f80a700b20b6c14f8541070e2b242838af3037217e40f840979592177c0b781650172016416982db012e0e1c18381b9031a1b0c33380c6817305a438b407f814e017c7d1855309ae141c567805f1dbe02e4043830f0f1e01fa05cc56f0a0e2b3c3198835116601ac53280b9046a37840c5830700fd029e5648507018a34ec0cb803b014d065e0628ac90a0e34ec17f80a7814e01fa0c7c46d198e083a062c05f16ce19ea053c0a70a820d7c1f680c5028710245a48cd0818b022c274849b16361a5a053c3070ade3b7c3708fa30812123426b80b1047218643bc8c5080b315bc56485df0a0e172c2a08d71018a168c2cb86971d1a05f41f7891f0812372c2348461014e02c41af807f04720f5c71380590b0a050c2ac40c59592141c062808704320c3c18585e100fe35c42a085df0ade172c24b8ff315e61c0c3428f5517f608e204bc0970aa20c3c1e840c59ae2150456485cb018a160464c855114ca1a5c2f088351d1a253476f813f0ca610ec38140c59592141c10c80c506be04fc76f818f00fd04fe564850706be15045798702818b2b242a085df043235c42e584971fe6244c57981910e063d5c0628135170e042c5df8bb1027e1f8a0c7cd710ade172c567870300e2118a01dc56f0bbe172c0018267171a1d042a98aa30116)))) (q (q (q (ReplayFast.packedGroup 6 0x7428e8543019215cc2e6804f0912150c52c85430192007453d81b31c06197429e8b4501c6090428e8515037a06fc2b985cd168e13c40218b2b0bb2039479384111671039626688411e2e22dc2f58ab481c7150c070c0c9003a29ec29e84ff05ba2f8415f849480f307444ba404f80ee2404268864f1dc100760278307003901be1348f86809f01e400ec543003a013c4e680c904820afc03b404f803a150c2b985cd093e17a476f8ad301c214ac0378bff0b8614e4047804f0c6503862b98ad31dbe313c077859913f101e62a1813d00f1034e1e285a480f3150c00e80d3139a17ac29e832b061a03242b985cd159607bc0c78cab046e168c5be8314803b150c29e80c900f2038400e888712e212642f5832b09e640c44a685cd14fe1c342898d8f053e018200ec0e300f20c1c072801d0bd63e84613858102723d84305401d81ca01e418385eb01c60d742b985cd1986007462684371d75039603c83070ae6038c2a18ad1197e2ffc2e1813d0d6e111a071c5430d26032403b40e1808201e206fc0150eba135a03cc54301920b8c2b9853d0d421a4c2a1853d016a150c06488aa805f2594127800b00f200ba064c301049502de03e8b7103d1016676f8058811f139c499408180fa36e2034c2dd019100c62448b4712ba3104055401b8a8602dc18680410bd600d4007856b0b9a29e429e830703960c3c01880df019a022c03485150a3a18d46e685c906021094047801b0b323844305833b1f8e0202047c08b001e101c3988080803701042f580690a7a0c0428e81b30ad6003c183832b129a169400d808e80d30c041878041061a00d453c853d0062037c2f58069001e0c1c0e580e10b9a038c5148c0281c7173456540e18ad60334045830d008217ac00785cd0b32168c1318e110c1601a42748ab901ea3f1c19d902881bf005c34681d70602272460140318b9a010429e85eb061a171c666830f060e00d453c800f0ad6037c066808b01c214746e683250062038c2cc85a304c6182c7e384e91e0e0202071c5eb008214f42e685c7006a29e41868ccd053e2f9a070c56b061e010401a8a79060e171c2e285cd0a7a17ac1868ccd01be03345ff843300d209ac60140df8d1a300c3f789c8819b0c342f5809d15460c0439d40c59346257205bc03500821272040c53d00a200d42b58543065629ec24c8a790102102431984e3061e05e415f82dd19aa2d1478680c4810300d40288543093214f40438069036618d400d8080811f15dc58d80f08103219474b810105ca044a03bca7b05ca03fa00dc0350a8629e453d82bf01fa1bb46e18077060e006a03bc5ab050620f2034c0350a86003c3498a79093229ec60680b705b9014601a85cd0bd2010420d84df1f363b342c5817516020c44618813109ee150c36d8a9a806b018c0348041057e150c3ea856b006a01441aa839480a302840348413008214f401a854306ce3b7c031837700a23f6c2a18a7b0ad610fc28f80df01d501460348edf0a7a0ddc02080a100a201a4020806305ba29ec00782bf06ce028420985cd0a7a0dbc01a80771fa2374407c8e4d041203aa03bc13f010236bc0f0403580c601a402082bf082602842e681a50c6a00d45008e391eda125c08e8a7b05c6023a034c0cd0a860d9c05080630ad614f4574806901c229a427985a500ee40c2070c56b0a7a018c1b380690a861a4c28f849f0b8629c453d844705ca0602034c06306ce15ac29e8ae90a8629ec066835d18521a4c5a2806901c639d407085a504a603dc81840e38a7a15ac5748c290d262d140708ec316da2572070c693206203844dc894f151206d412d8bce81c30db423f40cd8142018c2b585990e76376c305818709d102861b38063001e117405086071aed0286007806308ba179c2f485eb0bbe15ac57482dd14f60afc05040b5892a2f82050cc09168a1d5441b836d180d018e031835706ba15ac08d800f0b9a14f42a1851318521fb405085bf0b8e105417f830304921d0c0d8830103b502862a180630a2614f461487ed10ca028439f835506ba1734661843b016a17ac17c85c90fde22da05ac2e102263d1c2f4805081432e84031c56b0236003c29e80630d020f54034c543093d018e007830300d2162417f80a11e12018c02080230f1e021c05a80cd0826010400785890aee14f42b585cd0a86165c01a851f0d2613dc03e80f106ee0b843814035806a0c92066c303001e01a42c48f090ad60bfc031804100461e3c04380b50826028408d85cd1c72125c066817f1f921b8454282e102d6038428a81a50c6a0a0425540cd80c638e424b82ff0082008c3c7826b0769018e03485970606003c03485891e1215ac22882ff0fde0c1405a8263014214f42e6830106fa182408d8543076a3f2418d8105150a2d8424f8062816b1d646ca40a18c0a01a203bc49f163501a617f856b00ee2ffc2e683010046150c05080b50a7a37341bc80cd0b7e046c31a80e300d1033631a83010606182c19283050206277455186030872033203bc0b501420c040118543060614f4007856b023617342e185c50b7a0c947dd860b026e0c142bd89dd07b201dc5518693063a0c645a2807d028102d605083010046150c181853d009a15ac2e685e91dbe27e42098263064a02d428f40a18602008c2a183030a7a0134050830501ca3b7c13180b585c2) (ReplayFast.packedGroup 6 0x297462c887480d710340e8806b126e258c1b684f11fae1b1c294406b80fa3a9c033c65d0cd20202027ca17009e275a031c01d001d013e03e8a27003a13c4487804f0cba3a9a02ec055003a003c10482ff0bbe01da02ac5df00aa2c5c02e85df0de901762ef807d0bd22cbc0b18a5a80ab01542ef85e70cbe2d1202ac5df0bd6288201bcb0903b100ce2e381151f4a35fa00bc2ff0a86005c2f6854100660c041998ea90636078404a81c28067182400bc541002e150c18d83011c96076c34b85971d5201b466880331089005e18d80030a82392c18081db1d521a5c2e5846b06be10ec6cf4007800e16343eb831d0f2a0c0c00b403381722b841bb40238a462f82003c023000e1512011c2ff0b020c0434b83cb06063aa400bc61714c9001e064800e8003000406480068003001c00d800105fe00cc01180171dbe00b62cb80ee802f017400b80070b9a0bfc031802d00ce00cc01b8001004617cc3c780ef0b322ea41da4037800e00cc00082ff0046018c120805d002e173401680671b2a072c2b8834106a60d6c03582b100aa14f453380ef006e144c28e85770bea1bb43798dc30d3e1b2c03a826f0912403c38283af16f6242a03ac5cd0b9226bc20f802080d7001c01982ff00c6090402e80170b9a00b40338d9500d5015677c8287091e0152035c5f301ca2a1407389e6805b3b7c000c0070036001c02e80330482018c000802d05fe277c05a402d8ae23fa43f684d1043a0d5c08c400180c6001c01982410c6a00b470c8000805b0bfc00380170b9a017418085150059018e0078006806f175c2e98b19124e226c17589f68067001c019805d0b9a00dc26b8bb680ab1224564854f117500de031800680670c0400386930a2a00ca016c635005900ce003869301a217cc170805d000e1a4c17f86350d1a005c2e6899b005b114c0b38bf2803f02642424017800e003c2f385e90ba2001c02e89df0142122417f80ab1502371400b81b31095005e14389df0bea10bc37587d911c62b5c4724007860a001c00b80eb09aa0c042f986dd03a60b8407d401782f614ea003c0eb00ba015400b85690606001c2da85bd1b5a181464a855900663f1455283eb04be00340358c17183d001e00b805501d60fc400384d500ea062c0744007860203ac00b856900aa0fc402e85f3003e26440038036802f015418080eb00ba00b417f830307e2005c0c58ea9123a32c439e401787e20c0c00b809d00d6057c30080a5183d00b617f80eb060200b436e85d10122030c2d880ec814b0c0c1f88de112722472048c0eb05fe24aa02ac0a505fe0c04075818b00aa0f2c48e405581d602940c5809100a900b67f9802c814b03ac00b80f50116015645f8094802f015400b800700a602940ad40f584be17cc56640f18eae031c2444025913e0092075c86f060203ac17f83cb02f6161c3ce83030bce01743a384a70a7637842b78267012a230406540eb8602030c43782ff0796161c0b283030eb203bc04a81770dd20d9c05a40678e960e8a02ec05d09ba019c18080c30dd2017407584dd00ce0c040618a231f820bfc3ab80ec81d7019c07587470366017426e82ff0602030c511899901db03b424440eb80ba03ac03382ff09c2138c01380f109ba277c2f98aed01ce12740728b5a81e315b456780ef117e162c7498de100dd03be364891c81d717cc07580ef03162b32077c7230d560172075c723029e0172074c56916aa247202ec05d104a0c04061806700ba0bfc2448a1b004e158c2c082b90e8e182c0d985bd0d3a04ea02ec30101860bfc033805d09121f3450d8b3f01563f043ce82b902a62cf427880e911c23d142b0842f0cba2c9424085e902920542074c56f099e03bc0938dad1fd60c0c0658fed1165017618082ff004603a4077811f0186019c02e8a1b12ae2cfc055879d0572175c7bd80eb0cee15dc3778e4913be17d2077c4cf098612dc262842107ee0e746cd891c81d3019c074877081db286c55680aa81d3133407780ed0aee182c36485bf01d22982077c3010186019c0ce83e713be01744708a1b02a60ae421740ed8f3a0c0417f80c300ce047c075cb3d12ae2cfc0558f8d13a103862f484a91d9a027c08a8539186102d602e8287150200f47c6842f10f222ec5ba88d880cf173407080670a36324a033c0b50be6128405a80e70be621dc0758a8119720b8407e830700cd03ae05a80c901cb0174478828681c317345658692816b132c6888062810b246470189d280cf1bb46e18066809f176427e404398620bcc766401d8a86007418380e080830b7415f8a7b016900762a180c9003a29ec0d98041057e03f43768dc301ad0106042804f0a86032400e8a7b036614f45a28043110e25c472090311b521e245a78b3909e2103c1a280ab01ae09cc32e883f144a2cac0208a20808702142a1853d168a013c064801d14f614740d980e5008639043c484f11656176405580d704e61974307840d08220a1c0768b3881cb29ec27f82dd016902164b9804f003a147406485730b9a0e146138581044207ec3b38a651a76102418880850086055c4ee404f809e007428e85730b9a0394110822701d61e8463485a481d7165c0ac40e5809e007428a85cd202e2ff42cc8d9f07863912071c5a30f19013e02785430192007453d81b301c603f43768dc301ae0c1c071404f8482)) (q (ReplayFast.packedGroup 6 0x15fa01cc66114f6380a010c021015500ae72080ab04e625247818c1b018a002606b8008804339041398a7b0b2900260558da91c823fcc0ab804f169e00240098021003a0002010ca7b169e390405582731e5a36a2004c19f00c603940d680011b4a07b44f78048800b02b4022856f000a00840158013003a0c2c1838ff3008e23d46d48039046608dc626882b00120b74081813e807315bc0c380451fe600040d9805b04de1a0c7208a7b069d00ae01580218ade001402b8233046e2b4c01080ad008a03fc1858307009e0b7441a8edf1fd6135c01c8155020e04fa02bc021000a01140d9830b06120c1c02b8013003a0004567804f008a15bc6d48b4f01b605fc0968081007604ac31840578ade043c264403984fe04a2010c0d700ad004600e8acf025e18642c280110c9e0084039803907a5016e0b082f680af011403b4005815a0bd41008013000a02f4097803b11ea0074143840f00d602cc0008349169900160228da900d60804009801d000213bc002826905e207b43a286b90d9e214c771803b1f6e3faa002c0050402093402b81ed0ade0c2c47a8759009e03240ac8aa2800b01146d4806b04020074000834700b6004c17882f5049a015c0f680ad0ade026407f830b030e00141af804f1d9a2a8c7f584990162046c0a84099808a15bc11c81b31d4a1ae43678e990aee1c1c75286c10d4a39040c38f9b169e2ecc3dd809880b70804009801d000213bc03581ed008a15bc01d8da91dc60d1c0ca86d300b61a440e2419589de0e34771834706d1039e18382dd03c102d674d83b8815b011437f801d000215bc022816f016a02b40738a65061a169400985770b121e6c0ca81b3116606420cac56f1f722512073c2550621036e72081a30f762d3a064c0130ade0322056c30918ba02d40b780450ade06543e880ad01b608d430d81b303da004c064c01d0b4a1ff400040b582de37dc022c045094223e405a80b301ce2e4205ac56f008a23e425080ed0192035c5d280b51831011613380c90ade12d47e080c9008a23d45b3879d0a8906060cc870f030107166f98238800300045a04079800201e2018c001006101a6000806880ef000403b4089800202220e0c00114d504fe000813e837f000424a40d9800203620dec00111a906de00089ca8363000446941ad80022d120d4c001139d069600087808347000463e41a180021da20cec0010eed066e00087d4833300045954197800226e20c7c001146506360008a028317000449e4189800226920c0c00115fd05fe00088e682f700044c64179800225f20bbc00112e905d600089e882db0004506416b8002252a0b4c00112b9059e000892882c7000451041498002292208fc00113ad0436000890e8133000446e4013968e000604c80010026257a063c0c7071103f608f8e790075037626b80ec802703740c480fd0dda1aec00987470366142c2d78dc30219004e1b3801281b705bc3d78ae681870a1c2a1875705ce058c03e80db01860d2432c82e70fea1f9447688c5069a0c1c05540db850e150c3ab82e702c601f44ab885f01b619240f481eb0292096c1808a9082c7150c24082e70006149403e87f5105e1bdc42f415f8a862cf20aec92110ea278a0adc5e91ac6192c17f812682b306cc03741578ade049200cc1c300fa039c5e88019170d054e5ea838117b5054653f806a801b01f404b400b8016002400680e90502109407a40df868e116205bc0b701bd038605b80e0806f02dc01b4043816e010a0a6c0b70e95051605b8aec818302dc0604141816e3f7209ec0b70ed504ee05b8470827302dc1164133816e235a098c0b709b5018605b8060824f02dc5584125816e324a091c0b7072d047605b8ffc823702dc1ba4119816e234208bc0b70ca5045605b82a8822702dc7aa4105816e3d7a080c0b71b0503fe05b8b8c81f702dc0d440f9816e1bc207bc0b7034903d605b85c881e705ec4ca40ed816e180a075c0b703a503a6005800d0a0903962c0860a81af02dc64a406d816e395201dc06d0a862ccc01d806d80da2a2c3068b38805700ac26440d183764072036c301000201b459c40c3837205b2036c0030076286442c8b330a7e01b459a40b7816e06645ab40b78b96173c47c40b580261c4a059c013101d0296059819280db148419980f280d71164052806d003601ac56c40a5803a01b203ac07d050e141c0368349138a1fac21640138be60004009878900ea01ac07e86ed0d7600042f98ed3014306e4720407580ea0266035801d0035004e031800112be026400082d50026053407e86ed1b860c1c0dc80d68133000471140758002257a009c06b000217cc02780fd0dda19d403a830d060e004c49580a1112207b404c8e4081430c3c2b18c990b020c346b184cf1fd604cc04e8b1f01a5026603280aa802701d40318001002502462b3858f0f4d020641a856f13562a8a03ac0fd0dda1aec00085f3169e1e2403a895f0e9e40c203ac00101fa1bb46e1894d060e09042dc80d68027268c009895e809f013c2f5806b80020afa02ec5bd00b9013e027848880bb18143cc405585fe29ea027c055009e018c2ef85e7168a17ac50681d10bd2174400e8b1d129613c443a86630f022b12027c0550bbe179c5a285eb0bd2174402e8063003a013c0e8806b14a2253c0da80b680d709c4206806b122e) (ReplayFast.packedGroup 6 0x177c0c2802b00ce150c2fc8033008b070c0f040178006003c2ef8017092e3a7200bc003000e003c2ef801702de2aac3224017801e000c00c802b0bbe150c00b8d71066618dc0198053021610d402281e080a7003c2ef803300560ccc03e8be11ae2001c2a181e1038601147f98435086204dc3f480f90ec501162c28619026203dc14040338006178400740198006001c557800e802f0b6c001c00f0032000c24b8f47079600cc1828263008a3cbc00b4047838601f4669810b03fa2f42019c0030bf2177c03e802b092e2bcc0358543011618c41f780cb0e06070c21d8cd317a207f408580eb002d0066007800300323b7c24d4019879600cc00c80ee805b044c1b240198056003c2ef8053079600cc016806b000617e4036856d0a8601f424d80410f1e0064089889f00dd00b6202802c806700cc00780030bf201da019c00f00060f2c135878f093500be6ce80f4800f003c2ef8185001e177c0178feb00b62fb400382631d29001e007802b0bbe001c0a28033008e126c015800f066617e4017805b0bbe001c0a28033008e2bcc0358543082a132c2638b7f023a1f1c03b8b1502861bf4051813d1d82314203bc0170641019e07d81d880b700ac00785df000e0514019804715e601ac0178feb0a86023404389f11a7624741af861d0f52012e1bf809703c62ee2023cf9b00a6027a019c5df029a1a2a017c145006615bc017800f0bbe3fac0a1848d118100ce019800f0bbe00ac0258053008d00ce003800f0bbe150c0158ff3082a132c4f8811d1e7e130c01986ac80a70504426404b8ade003c04a85a504c22f1a023c00f0a860d7c035800d801a0542020c097163500be0a28007001e177c09981cb18ca07dc0208bc70c123a2458a856f08421a2c26284cf0b3200ba020c0030306005c7f34007801e177c2b1858101ca001c2ac84b101d9001e00785df01ca138c7f585c30082222c0828b1504d2001c022c3a70005010600785df15b6045a013c0d7004d00fe01581aa801f00ac199802b001e01140204031837e2f82007c031001e00f60158544806300c401581ad002613c401e81a100f205dc0bc81a900fa09d45f082dd06ce013c01f8609008d00f601581ad002613c401e8035000206c43af8052808f182c2bb854c807b013c018802b035a01f401e810d03a2176c03681b70d5100fe2b6860b0d9205f418c8ac6807b01f401581ad006215b40da803d033a047c31f83e9188205d42bb82570c161894077403d805606b42ed806710e900c601581ad006206240e08149031a00f43a982dd008a062c43a88b10cb900f60158332806300ac023856b0d42012c0238063003a01ac01a81cb005606b402d8345006201e40d48d210a3a33ea018c04700c60074035802b006a016c1a2804b035a004c27881bd02c600f457881690062176c41f81710a4e026c12e82590cf215e401f405b809e06b40b5816d0112074419581a5093229e4694404b805606b4023801d006a06cc17d81d905c201f40254057803a00ac0d682dd14f6012e5f08079036a1d4c08640478002011c3ab80450141011e000802b035a31e4000802b035a13b40238013009601e40bb817900fa176c13a850b1bea390435c804502b619a436281970536115410b404b800201f42d6804a808f011c029c07d0e3e012e701811e808f00ac0d6807900fa18a2015c5870f3a00ac023853d00960bfc180806b00a6150400081c30eae015c0ad8f9b002600ec61c84ef1da61ae436086c30d9e1a54333805b068e0e347718d0d076606a410a83290da1016e0c481c10109015e29e804b0602150402981c30eae03cc170849f16c23452029c04b0a820112025c5870a7a00ac2f3879d00a61504002804b02e613ec0cf8d63201a35f408a404b8056161c023853d00a615bc2a085a50f3a2d24058808300d6001453d800107de179c0b28057036608c402581330f9e0cf202bcda91c821f2405540539c3e15043ab81c314f62f42023c24704ae05943ce858700d6011c29e80531f36052c0a784e1106a150402b82c9060e246a02bc02b000229ec3ab80131b520d1c75286c30cb6199c72080c50f7e380c7b380d50156326c60d40538b3e00ec3ce853d005613642a0800100a63b7c1fe801300ae1d3435c8db10301015e000806b00560d1c0c481c11ff6052417f8da880a7011c29e854100021e740b28263004213a2023c541033500ae2b685410056011406b80468057150401582470ada1e742c381f500a61b2417f8a610122072c76f83f50a7a004c24c8a7903861d5c3d940538a8203ac26a856d008f07d403b402b805615b40b2879d0b0e169420284070a8214f44458001028a08d42748a61004100ae2b681650b0e014c2a0802b0e3216943ac83bb06060944126817305ba1524009402b8ada014c2a081650f3a1d2412380af13d602741fc81f501d612641e68150804301ac2f48e410f0e00840d981bb018a017c5a78349008e004c02b879d0c1600140d6857701561c9c39486b9071619cc01580fd1c09015e2b780ed1dbe139c41a804b04663ea40f680b4808f15bc07685e91dbe160407289f9106a012c7d48a64804317a476f85070042011c2b180e5048a0c1c091813b0afe15140d39010808f004c0108e410e3e0c1c0b140399c8229ec14540219c82141c0558021002600e433b806503da))) (q (q (ReplayFast.packedGroup 6 0x444001894d001d00465378ddf1529003e003800b1fe6035c035800d0ca20a1c01580030712003c43e882e801f1a8c35386bf0cce1e4c5188049145500362a18a908017150c00583011522002c1838301001a25342a180f1120a2482006c00b060e25342a18007005623cc4c5878b153228c400688c50ac60d0406f830f14e6033407184ac801b262c54c8a311ff62a7a005c543038601ac003802b000601b417f820916ee0b2c479835f017201f40084007801a00540038543002e2a42003c06b00fa002c001800f001a001c01581ad0a8a0b7403180350242013c1848feb03b60144034832b093229e47904017802a001c005802b0a86122450d815f0566255a00ac00b0006003c097800d000e00ac00a8017003a0064539865f13b5007649d865f120d0066015800700160034001800f025e005400b81b900fa3e2c12d864903ce27fc0e88afa802f26044d089670e4223da00ac06b0016001c0068489068e01f40dc83290a221b0c33382830b5e0574485875b1131004e0c5807f0319003e00782e70056001c006801315262564015800d001e004c0af807d1f1619fc12d89fb062d004e00780070a86070c015800b0666177c00680130b323a742fc81e0802701f40078543000e1d5c00785df0c1600ac005800d00263a3474e4013801e001c2a181c30056002c199800d05b633f2008cbd10bf2054c5e9400f8016000c184802b002200f4007804d002d00460088609007a00ac0d6800d0016000c007851d0666015439f805719f900460058003005600440078333002d004600a83410076001c00680010032004c7208c1b018a06ec1c18b4f1856004200cc02b035a00340058003000e158c2c080e5007e316c2f4801c802b00ac0d6800d0016000c00380150c1616fc2f4804f006a00642b1803f18b600767a8875700aa0b740e18cfc803300ac0d68007006a000401d800d002600643ab8ed30d86199c01c80d501261a0c6d440198e4e390460d80c50d821b0c0dd86950cce00e406a8093157a36a200ac5990056002c0018015000214cc007801780aa00c200ac02b0016000c00680070a0e0ccc0e180e680230d9c6d4400f801a002c57e400d80160bfc001400b8016001c00d802b06020c1c00689c5005e2cfa006c0070036002c1838301129a00340e1800f0eae06440198a6319e217e41528592801f001c4a6801b060e13bc3ab850b0d86199c078400d802600b4000400b800e006c18685eb129a00ac2b1858119320c1c18080e5035e05f41fa8117013a398425889dd024e038c010806b0732029a003c56f01da001c0078301060e0c3400580e502fa32642c0801d0ade00ac259800d004e0a3c176836701c6277427480a50722007c2ae84eb0b8a07b411183d3068201ac2a281190e4a1f64471801500220b9a00ac8a3114e120c450401184e6019433b86bd0bb22a1c23388da801b001c007830700160394259830d129a32642c0801d0ade00ac008800d1fd6061c0128019095e034c37080b107da32f40d980bf0a8a186409c8725002a22a444488e90f3e231200ac35f00d6253410585f9054a1cbc084870910aa1f9c0a3807a801b0044003800f06020c344a6800b01ca05f42c08c990ade00ac4ee84e91546064c1fc8029001a06b406c82e519ee008c679400d800e002c0728da5001e0c1c186856f193205f400889dd15463ab427483f90602064c115894d003a01ac00680a9066e298c1c481b9173d004600780070ade358c00a400f800e002c64c856f000603fc26482ff05da043a005c5eb00ba000a003c0070bd6177c0028002800f00dc0018309000e03fc00e856f0056003c0978367002e182c18580050eb2002c2d2801100820bfc02c404186160cac2748a7500820bdc11183d3166e0404074806080830bc4025823700e61e0a00bc0370006003c003856f0b2e00440378016801f00dc00180ff008e135c7f58007003a15bc015830b000a20d4035800f06be014c02085a480a73fac003830b106a0c2404e80ff003a15bc01585970162182c76d8239095e0bc42c28130808f00dc00182ff0ade00dc0c3805f008613cc035802b15e603fc00e80470019010603e8040808f0cdc74e4043803a00f201bc01d006e00f200ac01501b900de0218307008e00da025c3cd1bae08da023c307060200742b7802b002a0c3c7d18acf00e2016405c84d7016e10047cd87b501c100de4a6801d006e02ac4038ffb10bd00de015832b060201ac4a6801d032212240558273008e012c01b8f731649012e7b98a62808f3fec0af40438602253400e802b002601ac59f807500be0cac0c88f5910c62d0c594803789160db467985f919f100ce40380ab0fee18fc418402f81562a545a1862b12b500b605580c5039e3902010c0210001009613480198bd63fac2ce40178f0a182c18588be801f2bcc1bb8e7b0672010a005c1351ab6033c0174007803a2b3a001c00f0bbe00940018007126a00ac2a180170032002c01b803300d62bcc2cb802d00962c6a012c003001e177c0158edf030a18dc02d805308c2182c322816f004a01ac2a185f90b2e01f40238702804b003c2ef8003030a00ac76f805b00a61184305841d00d6005c2a182db00fa00cc2cb80250e05016e0a0837680a73b7c00780030bbe150c04780530ade2b3c41a8059021e04cc0604053801e) (ReplayFast.packedGroup 3 0x1c002856f01ae3cf401d840f060e109c4a6806b09121e8c055827300160f3c42f400b891225340dc88c4800b109c000806b0056030a000c009005606b400280030086006c000894d0626390406281bb18f2031a002c005000e2ddc036802b035a00241898209060e018c2b18001024a13b4006800b169d00360098188801700ec207831300921ae47208f8502c50026003802b001606b4006817b0012003c104830700c605d432f8000801f002c002800980160034003800900062534005800d031e05ec01581ad02ce006c06880008017002c006c2ff0602000a005c00b0ade001c092803b1fe6035c143800d0022)) (q (ReplayFast.packedGroup 2 0x3b7c18588b30102161430c8e97044e0ddc3818b6b08f1002e01580010006001c10482cb0172177c5bb854300da0d7c199806b00120c4c03e82db030a025c2d18044800b00042a18009000e00ac4a6800509120a1c5bb8ff301561d5c07882730cc61afc005895704b602ea005ce830dee2562002c0010a86) (ReplayFast.packedGroup 1 0x403585df0a860024189800700560014001806d16ee0c241af800b159e01f416d81850936))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27712 : (runProg 6 (evenMask 217) (s27712,get4 s27712 0) p27712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  intro h4 h20 h48 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27712 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1058,Z5458,Z1058,Z1058⟩,⟨(R Z2052 u48 48),(R (R Z6835 u4 4) u68 68),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z317 7),(R Z4937 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),Z5612,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,Z6978,Z2242,Z2242⟩,Z3620⟩,⟨⟨(R Z541 u76 76),(R Z5204 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5738,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u121 Z2550 121),Z7497,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3931⟩,⟨⟨Z770,(R Z5341 u90 90),Z770,Z770⟩,⟨Z1820,(R (R Z6734 u4 4) u68 68),Z1820,Z1820⟩,(R u127 (R u120 Z2853 120) 127),Z4416⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4807 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z5492 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R (R Z6864 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R u7 Z336 7),Z4969,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,Z5645,Z1370,Z1370⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7063,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3710⟩,⟨⟨Z609,(R (R Z5240 u48 48) u112 112),Z609,Z609⟩,⟨(R (R Z1658 u94 94) u128 128),Z5791,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2613,Z7570,Z2613,Z2613⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z5368 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1922,(R (R Z6754 u4 4) u68 68),Z1922,Z1922⟩,(R u120 Z2920 120),(R (R Z4526 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4849 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5527 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z6894,Z2180,Z2180⟩,Z3471⟩,⟨⟨(R u65 Z415 65),(R Z4998 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1402 20),(R Z5672 u100 100),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2342 u125 125),Z7173,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3782⟩,⟨⟨Z654,Z5269,Z654,Z654⟩,⟨Z1712,(R (R Z5841 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7743,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z4108⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5397 u48 48) u90 90) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,(R (R Z6785 u4 4) u68 68),Z1957,Z1957⟩,(R u121 Z2957 121),(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4884 u48 48) u76 76) u112 112),Z269,Z269⟩,⟨(R u120 Z1212 120),(R Z5589 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2216,Z6927,Z2216,Z2216⟩,Z3566⟩,⟨⟨Z484,(R (R Z5036 u48 48) u112 112),Z484,Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5698 u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2441 127),Z7300,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3837⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),Z6478,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2771 u125 125),(R (R (R Z4288 u48 48) u90 90) u112 112)⟩,⟨⟨(R u20 Z972 20),Z5435,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u7 Z1986 7),(R (R Z6808 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3046 121),(R Z4742 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4793 u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,Z5468,Z1072,Z1072⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z6842 u4 4) u68 68),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u71 Z321 71),(R Z4947 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5623,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2250,Z6996,Z2250,Z2250⟩,Z3651⟩,⟨⟨Z547,Z5213,Z547,Z547⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5759,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7512,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z787,(R Z5346 u90 90),Z787,Z787⟩,⟨(R (R Z1843 u4 4) u52 52),(R (R Z6740 u4 4) u68 68),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,(R u127 (R u120 Z2859 120) 127),Z4446⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4824 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5509 u100 100),Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6870 u4 4) u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u7 Z343 7),Z4974,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1378 95),(R (R (R Z5656 u48 48) u100 100) u112 112),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7075,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3716⟩,⟨⟨Z631,Z5245,Z631,Z631⟩,⟨(R u1 Z1674 1),(R (R Z5798 u48 48) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2637 u52 52),Z7614,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4036 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5375 u48 48) u90 90) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z6759 u4 4) u68 68),Z1928,Z1928⟩,(R u57 Z2940 57),Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4859 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),Z5540,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z6903,Z2187,Z2187⟩,Z3509⟩,⟨⟨(R u65 Z424 65),Z5012,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1406,(R (R (R Z5680 u48 48) u100 100) u112 112),Z1406,Z1406⟩,⟨(R Z2347 u125 125),Z7192,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3787⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5273,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,Z5855,Z1726,Z1726⟩,⟨Z2735,Z7759,Z2735,Z2735⟩,(R (R Z4226 u48 48) u112 112)⟩,⟨⟨(R Z915 u90 90),(R Z5404 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1965,(R (R Z6789 u4 4) u68 68),Z1965,Z1965⟩,(R (R u121 Z2964 121) u125 125),Z4644⟩⟩,⟨⟨⟨Z286,(R Z4894 u76 76),Z286,Z286⟩,⟨(R u120 Z1224 120),(R Z5594 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2222,Z6939,Z2222,Z2222⟩,Z3572⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5042,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5712,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2449 u112 112),Z7308,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5317 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),(R (R Z6715 u4 4) u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u126 Z2807 126),(R Z4308 u90 90)⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u52 52),Z5441,(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R u20 (R Z994 u4 4) 20) u52 52)⟩,⟨(R u7 Z1996 7),(R (R Z6813 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4799 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5474 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R (R Z6847 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3321⟩,⟨⟨(R u71 Z326 71),(R Z4954 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R (R Z5632 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2257,Z7037,Z2257,Z2257⟩,Z3672⟩,⟨⟨Z553,(R Z5223 u100 100),Z553,Z553⟩,⟨(R u95 Z1600 95),(R (R Z5770 u48 48) u112 112),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7523,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R Z3996 u76 76)⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5353 u90 90) u100 100),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1900,(R (R Z6744 u4 4) u68 68),Z1900,Z1900⟩,(R u127 Z2866 127),(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4832 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),Z5516,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2163,(R (R Z6877 u4 4) u68 68),Z2163,Z2163⟩,Z3427⟩,⟨⟨(R u71 Z364 71),Z4987,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1394,(R Z5661 u100 100),Z1394,Z1394⟩,⟨Z2323,Z7084,Z2323,Z2323⟩,Z3739⟩,⟨⟨Z644,(R Z5252 u100 100),Z644,Z644⟩,⟨(R u65 Z1694 65),Z5812,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2645 116),Z7648,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4070⟩,⟨⟨Z859,(R Z5380 u90 90),Z859,Z859⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6769 u4 4) u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2947 57),(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4864 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5557,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2196,Z6912,Z2196,Z2196⟩,Z3521⟩,⟨⟨(R u65 Z431 65),Z5016,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1410,(R Z5685 u100 100),Z1410,Z1410⟩,⟨(R u126 Z2391 126),Z7207,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3803⟩,⟨⟨Z691,(R (R Z5285 u48 48) u112 112),Z691,Z691⟩,⟨Z1743,(R (R Z5990 u4 4) u68 68),Z1743,Z1743⟩,Z2748,Z4248⟩,⟨⟨(R u20 Z926 20),(R Z5419 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1971,(R (R Z6796 u4 4) u68 68),Z1971,Z1971⟩,Z3018,(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨Z290,Z4924,Z290,Z290⟩,⟨(R u57 Z1239 57),Z5602,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,Z6955,Z2226,Z2226⟩,Z3579⟩,⟨⟨Z503,Z5052,Z503,Z503⟩,⟨(R u95 Z1484 95),Z5723,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u57 Z2518 57),Z7401,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3861⟩,⟨⟨(R u71 Z740 71),(R Z5321 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R (R Z6720 u4 4) u68 68),Z1791,Z1791⟩,(R u126 Z2815 126),(R (R Z4342 u48 48) u112 112)⟩,⟨⟨Z1044,(R Z5446 u100 100),Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R (R Z6819 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3060 121),(R (R Z4772 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4803 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5481 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R Z6859 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨(R u71 Z331 71),(R (R Z4959 u48 48) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u31 31),Z5638,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7056,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3690⟩,⟨⟨Z562,Z5236,Z562,Z562⟩,⟨(R u95 Z1637 95),Z5779,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u116 Z2598 116),Z7540,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5357 u90 90) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,(R (R Z6749 u4 4) u68 68),Z1914,Z1914⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R Z4486 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4842 u48 48) u76 76) u100 100) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R Z5523 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2169,Z6887,Z2169,Z2169⟩,Z3456⟩,⟨⟨(R Z386 u68 68),(R Z4994 u100 100),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1398,(R Z5666 u100 100),Z1398,Z1398⟩,⟨Z2332,Z7133,Z2332,Z2332⟩,Z3775⟩,⟨⟨Z650,(R (R Z5261 u48 48) u112 112),Z650,Z650⟩,⟨(R u65 Z1701 65),(R (R Z5821 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z7693,Z2651,Z2651⟩,Z4092⟩,⟨⟨(R u20 Z879 20),(R Z5388 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1952,(R (R Z6779 u4 4) u68 68),Z1952,Z1952⟩,(R u121 Z2952 121),Z4592⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1183 20),(R (R Z5570 u48 48) u112 112),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2209,Z6920,Z2209,Z2209⟩,Z3531⟩,⟨⟨Z453,(R (R Z5022 u48 48) u112 112),Z453,Z453⟩,⟨Z1427,(R (R (R Z5691 u48 48) u100 100) u112 112),Z1427,Z1427⟩,⟨Z2401,Z7293,Z2401,Z2401⟩,Z3824⟩,⟨⟨(R Z701 u94 94),(R (R Z5293 u48 48) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1756,Z6046,Z1756,Z1756⟩,(R Z2766 u125 125),(R Z4262 u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z5431 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1975,(R (R Z6801 u4 4) u68 68),Z1975,Z1975⟩,(R u57 Z3032 57),Z4716⟩⟩,⟨⟨⟨Z295,(R (R Z4930 u48 48) u112 112),Z295,Z295⟩,⟨(R u121 Z1276 121),Z5608,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z6968,Z2238,Z2238⟩,Z3594⟩,⟨⟨Z532,(R Z5198 u90 90),Z532,Z532⟩,⟨(R u95 Z1580 95),(R (R Z5732 u48 48) u112 112),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u121 Z2542 121),Z7470,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3866⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1815 u100 100),(R (R Z6727 u4 4) u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2837,(R (R Z4393 u48 48) u112 112)⟩,⟨⟨Z1051,(R Z5450 u100 100),Z1051,Z1051⟩,⟨(R u71 Z2021 71),(R (R Z6831 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 Z3117 116),(R Z4779 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4790 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1064,Z5462,Z1064,Z1064⟩,⟨(R Z2053 u56 56),(R (R Z6838 u4 4) u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z318 71),(R (R Z4940 u90 90) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5613,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2244,Z6988,Z2244,Z2244⟩,Z3633⟩,⟨⟨(R Z543 u76 76),(R Z5206 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5741,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u121 Z2551 121),Z7502,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z3947 u48 48) u112 112)⟩,⟨⟨Z779,(R Z5342 u90 90),Z779,Z779⟩,⟨Z1823,(R (R Z6735 u4 4) u68 68),Z1823,Z1823⟩,(R u120 Z2854 120),Z4430⟩⟩,⟨⟨⟨Z35,(R Z4808 u76 76),Z35,Z35⟩,⟨Z1105,Z5494,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R (R Z6865 u4 4) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R u7 Z337 7),Z4970,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 Z1372 95),(R Z5653 u100 100),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2295,Z7068,Z2295,Z2295⟩,Z3712⟩,⟨⟨Z620,Z5241,Z620,Z620⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,Z7582,Z2632,Z2632⟩,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z5369 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,(R (R Z6756 u4 4) u68 68),Z1923,Z1923⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4528 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5528 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z6895,Z2183,Z2183⟩,Z3472⟩,⟨⟨(R u65 Z418 65),(R Z5000 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1403 20),(R (R (R Z5673 u48 48) u100 100) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2344 u125 125),Z7174,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3783⟩,⟨⟨Z657,(R (R Z5270 u48 48) u112 112),Z657,Z657⟩,⟨Z1714,(R (R Z5843 u48 48) u112 112),Z1714,Z1714⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7744,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z4116⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5398 u48 48) u90 90) u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1959,(R (R Z6786 u4 4) u68 68),Z1959,Z1959⟩,(R u121 Z2961 121),Z4628⟩⟩,⟨⟨⟨Z270,(R (R (R Z4885 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨(R u120 Z1217 120),(R Z5590 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2217,Z6932,Z2217,Z2217⟩,Z3568⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5037 u48 48) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5703 u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u127 Z2443 127),Z7301,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3839⟩,⟨⟨(R u7 Z710 7),Z5308,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1761 u100 100),Z6554,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R u120 Z2800 120) 126),(R Z4292 u90 90)⟩,⟨⟨(R u20 Z975 20),(R (R Z5436 u48 48) u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u7 Z1987 7),(R (R Z6810 u4 4) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3047 121),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4794 u76 76) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,Z5469,Z1073,Z1073⟩,⟨Z2083,(R (R Z6843 u4 4) u68 68),Z2083,Z2083⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z4948 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5625 u48 48) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2251,Z6997,Z2251,Z2251⟩,Z3656⟩,⟨⟨Z549,(R (R Z5215 u48 48) u112 112),Z549,Z549⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R Z5761 u48 48) u112 112),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7515,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z798,(R Z5347 u90 90),Z798,Z798⟩,⟨Z1871,(R (R Z6741 u4 4) u68 68),Z1871,Z1871⟩,(R u127 (R u120 Z2860 120) 127),Z4452⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4826 u76 76) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,Z5510,Z1115,Z1115⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6871 u4 4) u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u7 Z344 7),Z4980,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 Z1379 95),(R Z5657 u100 100),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7076,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3733⟩,⟨⟨Z632,(R Z5247 u100 100),Z632,Z632⟩,⟨(R u1 Z1675 1),(R (R Z5800 u48 48) u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2640 116),Z7633,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4056⟩,⟨⟨(R u65 Z853 65),(R Z5376 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R (R Z6760 u4 4) u68 68),Z1931,Z1931⟩,(R u57 Z2941 57),Z4554⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5544 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z6905,Z2188,Z2188⟩,Z3512⟩,⟨⟨(R u65 Z427 65),Z5013,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1407,(R Z5681 u100 100),Z1407,Z1407⟩,⟨(R u126 Z2380 126),Z7203,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3789⟩,⟨⟨Z682,Z5275,Z682,Z682⟩,⟨Z1727,Z5858,Z1727,Z1727⟩,⟨(R (R Z2740 u54 54) u61 61),Z7763,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5406 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1966,(R (R Z6793 u4 4) u68 68),Z1966,Z1966⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨Z287,(R Z4899 u76 76),Z287,Z287⟩,⟨(R u120 Z1228 120),Z5598,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2223,Z6940,Z2223,Z2223⟩,Z3574⟩,⟨⟨(R Z491 u90 90),Z5043,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5715,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2507,Z7329,Z2507,Z2507⟩,Z3858⟩,⟨⟨(R u71 Z733 71),(R Z5318 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R (R Z6716 u4 4) u68 68),Z1765,Z1765⟩,(R u126 (R u120 Z2809 120) 126),Z4318⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u52 52),(R Z5443 u100 100),(R (R u20 (R Z996 u4 4) 20) u52 52),(R (R u20 (R Z996 u4 4) 20) u52 52)⟩,⟨(R u71 Z2007 71),(R (R Z6814 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4800 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5475,Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R (R Z6856 u4 4) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3339⟩,⟨⟨(R u71 Z327 71),Z4955,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1361,(R (R Z5633 u48 48) u112 112),Z1361,Z1361⟩,⟨Z2258,Z7038,Z2258,Z2258⟩,Z3674⟩,⟨⟨Z556,Z5225,Z556,Z556⟩,⟨Z1606,(R (R Z5772 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u116 Z2589 116),Z7524,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z3998 u76 76)⟩,⟨⟨(R Z808 u112 112),(R (R Z5354 u90 90) u100 100),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1902,(R (R Z6745 u4 4) u68 68),Z1902,Z1902⟩,(R u127 Z2868 127),(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4836 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),Z5519,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2164,(R (R Z6878 u4 4) u68 68),Z2164,Z2164⟩,Z3433⟩,⟨⟨(R u71 Z368 71),Z4989,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1395,(R Z5663 u100 100),Z1395,Z1395⟩,⟨Z2325,Z7091,Z2325,Z2325⟩,Z3754⟩,⟨⟨Z646,(R Z5253 u100 100),Z646,Z646⟩,⟨(R u65 Z1695 65),(R (R Z5817 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),Z7649,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4080⟩,⟨⟨Z864,(R Z5382 u90 90),Z864,Z864⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6772 u4 4) u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4572⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5566 u48 48) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6914,Z2198,Z2198⟩,Z3522⟩,⟨⟨Z436,Z5017,Z436,Z436⟩,⟨(R u20 Z1411 20),(R (R (R Z5687 u48 48) u100 100) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u126 Z2393 126),Z7227,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3805⟩,⟨⟨Z693,Z5287,Z693,Z693⟩,⟨Z1744,(R (R Z6002 u4 4) u68 68),Z1744,Z1744⟩,Z2757,(R Z4254 u90 90)⟩,⟨⟨Z943,Z5420,Z943,Z943⟩,⟨Z1972,(R (R Z6798 u4 4) u68 68),Z1972,Z1972⟩,(R u57 Z3020 57),(R (R Z4666 u48 48) u112 112)⟩⟩,⟨⟨⟨Z292,(R Z4925 u100 100),Z292,Z292⟩,⟨(R u57 Z1242 57),Z5603,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,Z6961,Z2228,Z2228⟩,Z3589⟩,⟨⟨Z514,(R Z5195 u90 90),Z514,Z514⟩,⟨(R u95 Z1485 95),(R (R Z5725 u48 48) u112 112),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 Z2535 121),Z7446,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3862⟩,⟨⟨(R u71 Z742 71),(R Z5322 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R (R Z6721 u4 4) u68 68),Z1805,Z1805⟩,(R u126 Z2816 126),(R (R Z4344 u48 48) u112 112)⟩,⟨⟨Z1046,(R (R (R Z5447 u48 48) u100 100) u112 112),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R (R Z6822 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071,(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4804 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5488 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),(R (R Z6860 u4 4) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨(R u71 Z332 71),Z4961,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1365,Z5639,Z1365,Z1365⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7058,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3691⟩,⟨⟨Z565,Z5237,Z565,Z565⟩,⟨(R u95 Z1638 95),Z5781,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u116 Z2599 116),Z7548,(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4014 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5358 u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,(R (R Z6750 u4 4) u68 68),Z1919,Z1919⟩,(R u120 Z2914 120),(R (R (R Z4488 u48 48) u100 100) u112 112)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4843 u76 76) u100 100),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1132 7),(R Z5524 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,Z6889,Z2173,Z2173⟩,Z3458⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1399 20),(R Z5667 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2334,Z7146,Z2334,Z2334⟩,Z3776⟩,⟨⟨Z651,Z5263,Z651,Z651⟩,⟨(R u65 Z1703 65),Z5828,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z7694,Z2665,Z2665⟩,(R (R Z4094 u48 48) u112 112)⟩,⟨⟨Z882,(R (R (R Z5390 u48 48) u90 90) u112 112),Z882,Z882⟩,⟨Z1954,(R (R Z6780 u4 4) u68 68),Z1954,Z1954⟩,(R u121 Z2953 121),(R (R Z4594 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4878 u76 76),Z247,Z247⟩,⟨(R u20 Z1193 20),Z5575,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2210,Z6922,Z2210,Z2210⟩,Z3534⟩,⟨⟨Z456,Z5023,Z456,Z456⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5693 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2423 u48 48),Z7294,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3830⟩,⟨⟨(R Z702 u94 94),(R (R Z5294 u48 48) u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1757,Z6154,Z1757,Z1757⟩,(R Z2767 u125 125),(R Z4276 u90 90)⟩,⟨⟨(R Z968 u84 84),Z5432,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1976,(R (R Z6802 u4 4) u68 68),Z1976,Z1976⟩,(R u57 Z3033 57),(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z296,Z4931,Z296,Z296⟩,⟨(R u121 Z1277 121),Z5609,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z6972,Z2239,Z2239⟩,Z3595⟩,⟨⟨Z535,(R Z5200 u90 90),Z535,Z535⟩,⟨(R u95 Z1581 95),(R (R Z5733 u48 48) u112 112),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u121 Z2544 121),Z7489,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3868⟩,⟨⟨(R u71 Z749 71),(R Z5335 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u100 100),(R (R Z6731 u4 4) u68 68),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2848 u56 56),(R (R Z4395 u48 48) u112 112)⟩,⟨⟨Z1053,Z5454,Z1053,Z1053⟩,⟨(R u71 Z2022 71),(R (R Z6832 u4 4) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u128 128),(R Z4782 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4791 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,Z5465,Z1067,Z1067⟩,⟨(R u120 Z2059 120),(R (R Z6840 u4 4) u68 68),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5615,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2245,Z6993,Z2245,Z2245⟩,Z3644⟩,⟨⟨(R Z544 u76 76),Z5209,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5748,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2556,Z7506,Z2556,Z2556⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z780 u48 48),(R Z5344 u90 90),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1829,(R (R Z6737 u4 4) u68 68),Z1829,Z1829⟩,(R u120 Z2855 120),Z4434⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4814 u76 76) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,Z5497,Z1106,Z1106⟩,⟨Z2131,(R (R Z6868 u4 4) u68 68),Z2131,Z2131⟩,Z3386⟩,⟨⟨(R u7 Z338 7),(R (R Z4972 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u95 Z1373 95),(R Z5654 u100 100),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2310,Z7070,Z2310,Z2310⟩,Z3713⟩,⟨⟨Z626,Z5242,Z626,Z626⟩,⟨(R u1 Z1666 1),(R (R Z5796 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u52 52),Z7606,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5371 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R (R Z6757 u4 4) u68 68),Z1924,Z1924⟩,(R (R u120 Z2928 120) u128 128),Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4854 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5530 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6896,Z2185,Z2185⟩,Z3501⟩,⟨⟨(R u65 Z421 65),Z5008,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1404,(R Z5674 u100 100),Z1404,Z1404⟩,⟨(R Z2345 u125 125),Z7176,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3784⟩,⟨⟨Z663,Z5271,Z663,Z663⟩,⟨Z1723,(R (R Z5845 u48 48) u112 112),Z1723,Z1723⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7750,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z4220⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5399 u48 48) u90 90) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1961,(R (R Z6787 u4 4) u68 68),Z1961,Z1961⟩,(R u121 Z2962 121),Z4632⟩⟩,⟨⟨⟨Z271,(R (R (R Z4887 u48 48) u76 76) u112 112),Z271,Z271⟩,⟨Z1222,(R (R (R Z5591 u48 48) u100 100) u112 112),Z1222,Z1222⟩,⟨Z2220,Z6934,Z2220,Z2220⟩,Z3569⟩,⟨⟨(R Z488 u76 76),(R (R Z5038 u48 48) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5708,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2444 127),Z7302,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3840⟩,⟨⟨(R u7 Z714 7),(R (R Z5315 u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u100 100),(R (R Z6713 u4 4) u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 Z2803 126),(R Z4300 u90 90)⟩,⟨⟨(R u20 Z981 20),Z5437,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R u7 Z1990 7),(R (R Z6811 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3048 121),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4795 u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,Z5471,Z1074,Z1074⟩,⟨(R u57 Z2086 57),(R (R Z6844 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z324 71),(R Z4950 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5627,Z1341,Z1341⟩,⟨Z2252,Z6998,Z2252,Z2252⟩,Z3658⟩,⟨⟨Z550,Z5216,Z550,Z550⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5768 u48 48) u112 112),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7516,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z3990 u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5350 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1879,(R (R Z6742 u4 4) u68 68),Z1879,Z1879⟩,(R u127 Z2862 127),Z4454⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4830 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,Z5513,Z1118,Z1118⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6873 u4 4) u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u71 Z362 71),(R (R Z4984 u48 48) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 Z1386 95),(R Z5658 u100 100),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7077,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3735⟩,⟨⟨Z635,(R Z5248 u100 100),Z635,Z635⟩,⟨(R u65 Z1689 65),Z5802,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),Z7639,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5377 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R Z6764 u4 4) u68 68),Z1937,Z1937⟩,(R u57 Z2945 57),Z4556⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5549,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2189,Z6906,Z2189,Z2189⟩,Z3515⟩,⟨⟨(R u65 Z428 65),(R (R Z5014 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1408 20),(R Z5682 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u126 Z2382 126),Z7204,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3792⟩,⟨⟨Z687,(R (R Z5278 u48 48) u112 112),Z687,Z687⟩,⟨Z1729,(R (R Z5958 u4 4) u68 68),Z1729,Z1729⟩,⟨(R (R Z2741 u54 54) u61 61),Z7765,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4236⟩,⟨⟨Z917,(R Z5408 u90 90),Z917,Z917⟩,⟨Z1968,(R (R Z6794 u4 4) u68 68),Z1968,Z1968⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨Z288,(R Z4921 u90 90),Z288,Z288⟩,⟨(R Z1229 u84 84),Z5600,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2224,Z6941,Z2224,Z2224⟩,Z3575⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5045,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5718 u48 48) u112 112),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z7333,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3859⟩,⟨⟨(R u71 Z736 71),(R Z5319 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,(R (R Z6717 u4 4) u68 68),Z1773,Z1773⟩,(R u126 (R u120 Z2812 120) 126),(R Z4322 u100 100)⟩,⟨⟨Z1023,(R Z5444 u100 100),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R (R Z6817 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3058 121),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4801 u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5476,Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R (R Z6857 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3341⟩,⟨⟨(R u71 Z329 71),Z4956,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1362 u31 31),(R (R Z5634 u48 48) u112 112),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2262,Z7054,Z2262,Z2262⟩,Z3677⟩,⟨⟨Z558,(R (R Z5228 u48 48) u112 112),Z558,Z558⟩,⟨Z1623,Z5775,Z1623,Z1623⟩,⟨(R u116 Z2590 116),Z7527,(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5355 u90 90) u100 100),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1905,(R (R Z6747 u4 4) u68 68),Z1905,Z1905⟩,(R u120 (R u116 Z2905 116) 120),(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4838 u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u94 94),(R Z5521 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,(R (R Z6880 u4 4) u68 68),Z2166,Z2166⟩,Z3446⟩,⟨⟨(R u71 Z369 71),(R Z4992 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u20 Z1396 20),(R Z5664 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2326,Z7103,Z2326,Z2326⟩,Z3756⟩,⟨⟨Z647,(R Z5254 u100 100),Z647,Z647⟩,⟨(R u65 Z1698 65),(R (R Z5818 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),Z7661,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4084⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6773 u4 4) u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2949 121),Z4576⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4869 u48 48) u76 76) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5567 u48 48) u112 112),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2204,Z6918,Z2204,Z2204⟩,Z3524⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨(R u20 Z1412 20),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u126 Z2394 126),Z7253,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3806⟩,⟨⟨Z696,Z5288,Z696,Z696⟩,⟨Z1746,(R (R Z6006 u4 4) u68 68),Z1746,Z1746⟩,Z2758,(R Z4256 u90 90)⟩,⟨⟨(R Z964 u84 84),(R (R Z5424 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1973,(R (R Z6799 u4 4) u68 68),Z1973,Z1973⟩,(R u57 Z3021 57),(R (R Z4668 u48 48) u112 112)⟩⟩,⟨⟨⟨Z293,Z4926,Z293,Z293⟩,⟨(R u57 Z1248 57),Z5604,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2236,Z6963,Z2236,Z2236⟩,Z3591⟩,⟨⟨Z515,(R (R Z5196 u90 90) u100 100),Z515,Z515⟩,⟨(R u95 Z1487 95),Z5727,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u121 Z2538 121),Z7449,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3863⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5325 u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1813 u100 100),(R (R Z6724 u4 4) u68 68),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2818 126),Z4350⟩,⟨⟨Z1049,(R Z5448 u100 100),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R (R Z6823 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3095 u52 52) u58 58),(R (R (R Z4777 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4805 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5489 u48 48) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R (R Z6862 u4 4) u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378⟩,⟨⟨(R u71 Z333 71),Z4962,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1366 u31 31),Z5641,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7061,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3707⟩,⟨⟨(R Z572 u4 4),Z5238,(R Z572 u4 4),(R Z572 u4 4)⟩,⟨(R u95 Z1640 95),Z5784,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u116 Z2602 116),Z7553,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4016 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5361 u90 90) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,(R (R Z6751 u4 4) u68 68),Z1920,Z1920⟩,(R u120 (R u116 Z2916 116) 120),Z4520⟩⟩,⟨⟨⟨Z88,(R (R Z4845 u76 76) u100 100),Z88,Z88⟩,⟨(R u7 Z1135 7),(R (R (R Z5525 u48 48) u100 100) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,Z6891,Z2175,Z2175⟩,Z3469⟩,⟨⟨(R u1 Z392 1),(R Z4996 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1400,(R Z5668 u100 100),Z1400,Z1400⟩,⟨Z2336,Z7147,Z2336,Z2336⟩,Z3778⟩,⟨⟨Z652,Z5266,Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z5838 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7696,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4096 u48 48) u112 112)⟩,⟨⟨Z897,(R Z5391 u90 90),Z897,Z897⟩,⟨Z1955,(R (R Z6782 u4 4) u68 68),Z1955,Z1955⟩,(R u121 Z2955 121),(R (R Z4596 u48 48) u112 112)⟩⟩,⟨⟨⟨Z267,(R Z4881 u76 76),Z267,Z267⟩,⟨(R u20 Z1194 20),Z5582,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2212,Z6925,Z2212,Z2212⟩,Z3563⟩,⟨⟨Z459,Z5027,Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5694 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 Z2439 127),Z7295,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3833⟩,⟨⟨(R Z703 u94 94),(R (R Z5296 u48 48) u112 112),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1758,Z6362,Z1758,Z1758⟩,(R Z2769 u125 125),(R Z4280 u90 90)⟩,⟨⟨Z969,Z5433,Z969,Z969⟩,⟨Z1977,(R (R Z6806 u4 4) u68 68),Z1977,Z1977⟩,(R u57 Z3034 57),(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z297,Z4933,Z297,Z297⟩,⟨(R u121 Z1279 121),(R (R Z5610 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z6974,Z2240,Z2240⟩,Z3613⟩,⟨⟨Z538,(R (R (R Z5201 u48 48) u90 90) u112 112),Z538,Z538⟩,⟨(R u95 Z1582 95),(R (R Z5734 u48 48) u112 112),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u121 Z2547 121),Z7491,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3875⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5338 u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1817,(R (R Z6732 u4 4) u68 68),Z1817,Z1817⟩,(R (R Z2849 u56 56) u63 63),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨Z1054,Z5455,Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R (R Z6833 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3204 126),(R (R Z4784 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4792 u48 48) u76 76) u90 90) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,(R (R Z5466 u48 48) u112 112),Z1070,Z1070⟩,⟨(R u120 Z2072 120),(R (R Z6841 u4 4) u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨(R u71 Z320 71),(R Z4946 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1312 u58 58),(R (R Z5618 u48 48) u112 112),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2246,Z6995,Z2246,Z2246⟩,Z3645⟩,⟨⟨Z545,Z5211,Z545,Z545⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5754 u48 48) u112 112),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2560,Z7508,Z2560,Z2560⟩,(R Z3976 u76 76)⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5345 u48 48) u90 90) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R Z6738 u4 4) u68 68),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,(R u127 (R u120 Z2856 120) 127),(R (R Z4444 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4819 u48 48) u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5504,Z1108,Z1108⟩,⟨Z2136,(R (R Z6869 u4 4) u68 68),Z2136,Z2136⟩,Z3388⟩,⟨⟨(R u7 Z342 7),Z4973,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 Z1374 95),(R Z5655 u100 100),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7072,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3715⟩,⟨⟨Z629,Z5243,Z629,Z629⟩,⟨(R u1 Z1672 1),(R (R Z5797 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),Z7607,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5374 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R (R Z6758 u4 4) u68 68),Z1925,Z1925⟩,(R u57 Z2939 57),Z4540⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4857 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5535 u48 48) u112 112),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2186,Z6901,Z2186,Z2186⟩,Z3508⟩,⟨⟨(R u65 Z422 65),Z5010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1405 20),(R Z5676 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2346 u125 125),Z7185,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3786⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5272,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1724,(R (R Z5848 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2719,Z7754,Z2719,Z2719⟩,Z4224⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5401 u48 48) u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,(R (R Z6788 u4 4) u68 68),Z1963,Z1963⟩,(R u121 Z2963 121),Z4636⟩⟩,⟨⟨⟨Z285,(R Z4889 u76 76),Z285,Z285⟩,⟨(R u120 Z1223 120),(R Z5593 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2221,Z6936,Z2221,Z2221⟩,Z3570⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5040 u48 48) u112 112),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5710 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u127 Z2446 127),Z7307,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3841⟩,⟨⟨(R u7 Z716 7),(R Z5316 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,(R (R Z6714 u4 4) u68 68),Z1763,Z1763⟩,(R u126 Z2806 126),(R Z4306 u90 90)⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5438,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R u7 Z1995 7),(R (R Z6812 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4797 u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,Z5473,Z1075,Z1075⟩,⟨(R u57 Z2089 57),(R (R Z6845 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319⟩,⟨⟨(R u71 Z325 71),Z4953,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1349,Z5628,Z1349,Z1349⟩,⟨Z2256,Z7012,Z2256,Z2256⟩,Z3671⟩,⟨⟨Z552,Z5220,Z552,Z552⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5769 u48 48) u112 112),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7518,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z3992 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5352 u90 90) u100 100),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1899,(R (R Z6743 u4 4) u68 68),Z1899,Z1899⟩,(R u127 Z2865 127),Z4462⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4831 u48 48) u76 76) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R (R Z5514 u48 48) u112 112),Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6874 u4 4) u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u71 Z363 71),Z4985,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,(R Z5659 u100 100),Z1391,Z1391⟩,⟨Z2322,Z7083,Z2322,Z2322⟩,Z3737⟩,⟨⟨Z641,(R (R (R Z5251 u48 48) u100 100) u112 112),Z641,Z641⟩,⟨(R u65 Z1692 65),Z5805,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2643 116),Z7646,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4068⟩,⟨⟨(R u65 Z856 65),(R Z5378 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6765 u4 4) u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2946 57),(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5552 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6909,Z2194,Z2194⟩,Z3519⟩,⟨⟨(R u65 Z430 65),Z5015,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1409 20),(R Z5683 u100 100),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 Z2384 126),Z7205,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3801⟩,⟨⟨Z689,Z5283,Z689,Z689⟩,⟨Z1734,(R (R Z5962 u4 4) u68 68),Z1734,Z1734⟩,⟨(R (R Z2744 u54 54) u61 61),Z7799,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4240⟩,⟨⟨(R u20 Z921 20),(R Z5413 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1969,(R (R Z6795 u4 4) u68 68),Z1969,Z1969⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4654 u48 48) u112 112)⟩⟩,⟨⟨⟨Z289,Z4922,Z289,Z289⟩,⟨Z1235,(R (R Z5601 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2225,Z6946,Z2225,Z2225⟩,Z3577⟩,⟨⟨Z493,Z5047,Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z5720,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7359,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3860⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R Z5320 u48 48) u90 90) u112 112),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1787,(R (R Z6719 u4 4) u68 68),Z1787,Z1787⟩,(R u126 (R u120 Z2813 120) 126),Z4334⟩,⟨⟨Z1032,(R Z5445 u100 100),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R (R Z6818 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3059 121),(R (R Z4768 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4802 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5479,Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R (R Z6858 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨(R u71 Z330 71),Z4957,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1363 u31 31),(R (R Z5636 u48 48) u112 112),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2271,Z7055,Z2271,Z2271⟩,Z3679⟩,⟨⟨Z559,Z5233,Z559,Z559⟩,⟨(R (R Z1627 u30 30) u31 31),Z5777,(R (R Z1627 u30 30) u31 31),(R (R Z1627 u30 30) u31 31)⟩,⟨Z2596,Z7530,Z2596,Z2596⟩,(R Z4010 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R (R Z5356 u48 48) u90 90) u100 100) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1911,(R (R Z6748 u4 4) u68 68),Z1911,Z1911⟩,(R u120 (R u116 Z2910 116) 120),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4839 u76 76) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R Z5522 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2167,Z6884,Z2167,Z2167⟩,Z3454⟩,⟨⟨(R u71 Z370 71),(R Z4993 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1397,(R (R (R Z5665 u48 48) u100 100) u112 112),Z1397,Z1397⟩,⟨Z2330,Z7107,Z2330,Z2330⟩,Z3763⟩,⟨⟨Z649,(R Z5256 u100 100),Z649,Z649⟩,⟨(R u65 Z1700 65),(R (R Z5819 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),Z7691,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4088⟩,⟨⟨(R u20 Z877 20),(R Z5385 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1951,(R (R Z6775 u4 4) u68 68),Z1951,Z1951⟩,(R u121 Z2951 121),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4870 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5568 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2207,Z6919,Z2207,Z2207⟩,Z3528⟩,⟨⟨Z452,Z5021,Z452,Z452⟩,⟨(R u20 Z1414 20),(R (R (R Z5689 u48 48) u100 100) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2396 u112 112),Z7267,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3823⟩,⟨⟨(R Z699 u94 94),(R (R Z5292 u48 48) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1755,(R (R Z6014 u4 4) u68 68),Z1755,Z1755⟩,Z2761,(R Z4260 u90 90)⟩,⟨⟨(R Z966 u84 84),Z5429,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,(R (R Z6800 u4 4) u68 68),Z1974,Z1974⟩,(R u57 Z3022 57),Z4676⟩⟩,⟨⟨⟨Z294,Z4927,Z294,Z294⟩,⟨(R u121 Z1274 121),Z5606,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z6965,Z2237,Z2237⟩,Z3593⟩,⟨⟨Z519,(R Z5197 u90 90),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),Z5730,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7452,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3864⟩,⟨⟨(R u71 Z746 71),(R (R Z5328 u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),(R (R Z6725 u4 4) u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2825,Z4364⟩,⟨⟨Z1050,(R Z5449 u100 100),Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R (R Z6829 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z3106 116),(R Z4778 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5490 u48 48) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R (R Z6863 u4 4) u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨Z334,Z4964,Z334,Z334⟩,⟨(R u95 Z1368 95),Z5643,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7062,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3708⟩,⟨⟨Z599,Z5239,Z599,Z599⟩,⟨Z1649,(R (R Z5789 u48 48) u112 112),Z1649,Z1649⟩,⟨Z2611,Z7563,Z2611,Z2611⟩,(R Z4020 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5366 u48 48) u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1921,(R (R Z6753 u4 4) u68 68),Z1921,Z1921⟩,(R u120 (R u116 Z2917 116) 120),Z4524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4847 u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5526 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6893,Z2177,Z2177⟩,Z3470⟩,⟨⟨(R u1 Z398 1),(R Z4997 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1401,(R Z5670 u100 100),Z1401,Z1401⟩,⟨Z2339,Z7158,Z2339,Z2339⟩,Z3780⟩,⟨⟨Z653,Z5268,Z653,Z653⟩,⟨Z1706,(R (R Z5839 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u116 Z2694 116),Z7742,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4100⟩,⟨⟨Z909,(R Z5392 u90 90),Z909,Z909⟩,⟨Z1956,(R (R Z6783 u4 4) u68 68),Z1956,Z1956⟩,(R u121 Z2956 121),Z4602⟩⟩,⟨⟨⟨Z268,(R (R (R Z4883 u48 48) u76 76) u112 112),Z268,Z268⟩,⟨Z1210,(R Z5588 u100 100),Z1210,Z1210⟩,⟨Z2213,Z6926,Z2213,Z2213⟩,Z3564⟩,⟨⟨Z473,(R (R Z5029 u48 48) u112 112),Z473,Z473⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5696 u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2440,Z7297,Z2440,Z2440⟩,Z3835⟩,⟨⟨(R Z704 u94 94),Z5298,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1759 u100 100),Z6386,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2770 u125 125),(R Z4284 u90 90)⟩,⟨⟨(R u20 Z971 20),Z5434,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1984 7),(R (R Z6807 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R u121 Z3045 121) 127),(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z298,Z4935,Z298,Z298⟩,⟨(R u121 Z1280 121),Z5611,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z6976,Z2241,Z2241⟩,Z3615⟩,⟨⟨(R Z540 u76 76),(R Z5203 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5736 u48 48) u112 112),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u121 Z2548 121),Z7493,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3881⟩,⟨⟨Z758,(R (R Z5340 u90 90) u100 100),Z758,Z758⟩,⟨Z1819,(R (R Z6733 u4 4) u68 68),Z1819,Z1819⟩,(R u120 Z2852 120),Z4408⟩,⟨⟨Z1056,(R (R Z5457 u48 48) u112 112),Z1056,Z1056⟩,⟨Z2030,(R (R Z6834 u4 4) u68 68),Z2030,Z2030⟩,(R u126 Z3205 126),(R (R Z4786 u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27712 ok27712)
