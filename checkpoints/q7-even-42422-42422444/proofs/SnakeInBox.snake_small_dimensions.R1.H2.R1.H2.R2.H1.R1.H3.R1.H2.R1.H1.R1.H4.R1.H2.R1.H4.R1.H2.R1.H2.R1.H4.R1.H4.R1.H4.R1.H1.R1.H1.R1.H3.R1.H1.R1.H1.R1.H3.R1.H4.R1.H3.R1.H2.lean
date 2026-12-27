import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s35246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8191264170624869285896) (lf 155653)) (node (lf 8191210140627843104918) (lf 139653010219104) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 1144039662563393600) (lf 17114325175) (lf 17114325175)) (node (lf 1576312102153994270) (lf 12349259798) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 221195) (lf 85770966892555) (lf 7969930269934786052116) (lf 221195)) (node (lf 15503581351) (lf 1080949679992766492) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 8855446073854818779212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 1103489671985922086) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 119858848129076) (lf 891817192172601406) (lf 11879587985)) (node (lf 12819243183) (lf 9150593961442522431532) (lf 12819243183) (lf 12819243183)) (node (lf 12248998395249496195084) (lf 139653010899040) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007219) (lf 130854635290686) (lf 2007219) (lf 2007219))) (node (node (lf 972878685320413320) (lf 112159246417996) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 7010591510958326464662) (lf 8855473082258443518004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085524113) (lf 1103492968507588616) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293455) (lf 7305586267904576503816) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3457357) (lf 7305604284502109274124) (lf 1597575)) (node (lf 10805813393) (lf 1117019159478976523) (lf 10805813393) (lf 10805813393)) (node (lf 106115557105825) (lf 1035937872303784008) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 134702523695130) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 85767544340491) (lf 7969876227838769135638) (lf 112710479126669)) (node (lf 101166211170440) (lf 1144037461124186140) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933703852103) (lf 131948912230484) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621357445350457416) (lf 107763548586026) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 14161240211) (lf 100064618512438) (lf 7674737351848366751806) (lf 14161240211)) (node (lf 106114751783085) (lf 8412580087702768582708) (lf 106114751783085) (lf 106114751783085)) (node (lf 990904631520952460) (lf 9150621011627589025888) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781943) (lf 1103500669249847366) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 125353386082388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 119858981945398) (lf 12953526453) (lf 12953526453)) (node (lf 186922681532436) (lf 91268860657676) (lf 186922681532436) (lf 186922681532436)) (node (lf 3440925) (lf 7010483398720960593928) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3162463) (lf 882806691430170636) (lf 4630683653)) (node (lf 11476967587) (lf 9150359765465805717532) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 139652608098376) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764496) (lf 1103478676466827296) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1187975) (lf 139648445939723) (lf 8781442900588476366880) (lf 1187975)) (node (lf 24741897609229) (lf 9150449846254446313516) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 1117018059967332436) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194343) (lf 1103490772168654896) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447049751) (lf 119859653435456) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 8412634130898297126964) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 16442818572) (lf 16040730831) (lf 16040730831)) (node (lf 140204310257855) (lf 130856380121176) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 121506572230797) (lf 125353386082390) (lf 121506572230797) (lf 121506572230797)) (node (lf 12013887643) (lf 9150485886046581620800) (lf 12013887643) (lf 12013887643)) (node (lf 53332287332425) (lf 1103503963892465676) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 8191102041038283653128) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3285391) (lf 7969687075554907602964) (lf 581639)) (node (lf 15369347237) (lf 1144019868937879580) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342661) (lf 1026932871938080844) (lf 112713432342661) (lf 112713432342661)) (node (lf 195719848296484) (lf 1103489671851704356) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 2214731789) (lf 1116987274648551468) (lf 1071957877524906022) (lf 2214731789)) (node (lf 792728653582860428) (lf 1026915279752036396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1486230763019452426) (lf 1080987063388209238) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 9372026984762097385646) (lf 13557497930) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14564139159) (lf 109960491614280) (lf 14564139159) (lf 14564139159)) (node (lf 9002857885867424759956) (lf 1116991671688151092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901283135817486237712) (lf 1103463281693196296) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3514795) (lf 5903624711100845686792) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 131956025982987) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1035933474257289280) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 108861583835156) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3506485) (lf 7231979435594699227144) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 8781623031379431981064) (lf 286739)) (node (lf 53330676293661) (lf 1035953265466703883) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551833759) (lf 9150666030031676768320) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862863) (lf 1103490770423824406) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1269899) (lf 9060401163) (lf 828750302432985110) (lf 1269899)) (node (lf 12416508069) (lf 1026906483659030556) (lf 12416508069) (lf 12416508069)) (node (lf 127007486189767) (lf 8855464088253328293964) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108012517094375590) (lf 1103496269055787046) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 891820490707484740) (lf 1204243)) (node (lf 16040452267) (lf 8855473077860397006892) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 139653279334500) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 111063828348996) (lf 1859795) (lf 1859795))) (node (node (lf 1270031589472165898) (lf 1008918473160097803) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 9076653869361651826838) (lf 1144046258827952180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8265082710607389065360) (lf 1103503963624030216) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162391) (lf 8191029983444245594120) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3342673) (lf 7231844329804901122060) (lf 1335443)) (node (lf 123705863938193) (lf 139653412905062) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194305052832) (lf 119860189904968) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457250336) (lf 1103490770692259866) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112711552835717) (lf 1008892084880637963) (lf 7231844337501482516506) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 1144039660147474460) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964745) (lf 125358956118100) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878283) (lf 114360618450986) (lf 16040878283) (lf 16040878283))) (node (node (lf 46732801187861) (lf 1008906378532012043) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 12953460909) (lf 1144019870548492340) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 1144050659827318880) (lf 5436465223) (lf 5436465223)) (node (lf 136905775325369) (lf 1103496271471706186) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944730714125) (lf 131950455947348) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 9150611981338590085174) (lf 16711622837) (lf 16711622837)) (node (lf 48934106488855) (lf 134702523580428) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178785) (lf 7674566185375712411656) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 7305766414088694906892) (lf 11074084997)) (node (lf 12013854883) (lf 8486313007608072929308) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 8486529204579442917448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 1103486373048336416) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1302667) (lf 864785690750451723) (lf 7674737335355692335136) (lf 1302667)) (node (lf 1351106279510458380) (lf 8855337969871575646252) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119310502125705) (lf 139653412601940) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735783) (lf 1103496269726875696) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 1035933476472012864) (lf 10671546515) (lf 10671546515)) (node (lf 12282388627) (lf 1144026467618357300) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 16443031590) (lf 14966972615) (lf 14966972615)) (node (lf 140204243140798) (lf 6124949611188743929864) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 121506840682637) (lf 131950455947350) (lf 121506840682637) (lf 121506840682637)) (node (lf 103366039781530) (lf 1144026468423663680) (lf 103366039781530) (lf 103366039781530)) (node (lf 136904298930377) (lf 1103472078591655956) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457325) (lf 8191120055436793167880) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3482023) (lf 7305703368091958116372) (lf 1630343)) (node (lf 125905692565637) (lf 8412616103305648078876) (lf 125905692565637) (lf 125905692565637)) (node (lf 918844288368394372) (lf 139651667624012) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134155788124324) (lf 1103496268921569316) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 3288473609) (lf 819754097288069172) (lf 8781587019075087368230) (lf 3288473609)) (node (lf 3288719403) (lf 1008900880974135340) (lf 3288719403) (lf 3288719403)) (node (lf 13758980291) (lf 1080989262411497558) (lf 13758980291) (lf 13758980291)) (node (lf 62129856716849) (lf 14497022040) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416360585) (lf 1008916274136809483) (lf 12416360585) (lf 12416360585)) (node (lf 1499191) (lf 1080983769416859700) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 1103469878763061256) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 7305577260705321746440) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 136354072715384) (lf 6375596055) (lf 6375596055)) (node (lf 1432179319744348190) (lf 1008926176184107072) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 999919527894007962) (lf 1103503964429336596) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 7969849198544423469064) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 828744804203675660) (lf 1106053)) (node (lf 10625756967207516225552) (lf 1117018060974129252) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926223028272) (lf 981896882375196744) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621479630) (lf 118757322850326) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 24740957921293) (lf 810733703893778460) (lf 891813891356016662) (lf 24740957921293)) (node (lf 12416508041) (lf 139648446414876) (lf 12416508041) (lf 12416508041)) (node (lf 1035937878814244998) (lf 9150621000632472748108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6913040457) (lf 1103503965637296166) (lf 6913040457) (lf 6913040457))) (node (node (lf 10134659219) (lf 1080962874132037643) (lf 936857586492899398) (lf 10134659219)) (node (lf 1450033) (lf 1144046258291081260) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 1117024663613931632) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 118760409858116) (lf 2040053) (lf 2040053))) (node (node (lf 120407194837147) (lf 1117004866834595916) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 9150449851752004452406) (lf 12416639157) (lf 12416639157)) (node (lf 8855446076609772716176) (lf 1103464381473275916) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293463) (lf 7305604282303086018568) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3473749) (lf 7969732107153134878732) (lf 1089541)) (node (lf 15101075617) (lf 139654083772427) (lf 15101075617) (lf 15101075617)) (node (lf 4765294659) (lf 1080973869248593992) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 1103500666297057306) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 7527046280383705464964) (lf 1035913685262712860) (lf 8191210137324945391642) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 9150666010240467468316) (lf 11611234467) (lf 11611234467)) (node (lf 44535120437257) (lf 17047437396) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973761226) (lf 1103512761998884906) (lf 15973761226) (lf 15973761226))) (node (node (lf 10537312403) (lf 1080963973643681803) (lf 8191264204709729747014) (lf 10537312403)) (node (lf 132504104607917) (lf 981894682009731124) (lf 132504104607917) (lf 132504104607917)) (node (lf 6375989323) (lf 9150666049822886068324) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 1103512764146368586) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279038238836817932) (lf 136348770959444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2039993) (lf 7527172407557188288576) (lf 2039993) (lf 2039993)) (node (lf 1540279456911376406) (lf 107761535320076) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3195173) (lf 8191093033839028895752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 7969885229540465754124) (lf 13221601413)) (node (lf 55528894341157) (lf 7379517370382741323804) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 8855473093253559795784) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1103492970118201376) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433735) (lf 918828891312324652) (lf 7969786163542802956324) (lf 1433735)) (node (lf 97318390292621) (lf 918828887755554860) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 123159932829782) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735727) (lf 1103503966308384816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 819742003734659206) (lf 1116998268757737483) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 20669964324) (lf 1035926877187506228) (lf 20669964324) (lf 20669964324)) (node (lf 53331750412365) (lf 16443228222) (lf 53331750412365) (lf 53331750412365)) (node (lf 3187075) (lf 7231754255613330292744) (lf 3187075) (lf 3187075))) (node (node (lf 8117414157133615939724) (lf 136348770959446) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548461) (lf 1026926274868314176) (lf 1548461) (lf 1548461)) (node (lf 136354476007624) (lf 1103478675661520916) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211569) (lf 7969786148149640167432) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 999900282278887444) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 8412634117704157593628) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878649892996) (lf 1080976068271849548) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6912794663) (lf 1103503965503078436) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219409) (lf 900818886352863243) (lf 7969885246033140170794) (lf 5436219409)) (node (lf 3154468903) (lf 139649520156716) (lf 3154468903) (lf 3154468903)) (node (lf 14698504387) (lf 1117019159478976598) (lf 14698504387) (lf 14698504387)) (node (lf 16175186128) (lf 15973417070) (lf 16175186128) (lf 16175186128))) (node (node (lf 14563942537) (lf 1035937874786959432) (lf 14563942537) (lf 14563942537)) (node (lf 170427993604118) (lf 8486511179185817124916) (lf 170427993604118) (lf 170427993604118)) (node (lf 132506252353743) (lf 1103475376321282056) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178765) (lf 8191020976244990836744) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1026943867054456843) (lf 12819112095) (lf 12819112095)) (node (lf 17114341567) (lf 8412724209487914467392) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 1103472078725873686) (lf 15101305037) (lf 15101305037)) (node (lf 3309887) (lf 7674728314962298044424) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 6272586616372495335436) (lf 1597573)) (node (lf 123705863954589) (lf 1080990363466727526) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421881) (lf 109956934828104) (lf 106115691421881) (lf 106115691421881)) (node (lf 1144037465621381278) (lf 1103475377529241626) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 81000834017446539126980612) (lf 900805692213133323) (lf 999900282413105174) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 1117012564825276444) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 14630436948) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098341) (lf 96768432144426) (lf 8121098341) (lf 8121098341))) (node (node (lf 10403111059) (lf 139650057429044) (lf 936859785516154954) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 9150404814656219037748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793800333) (lf 8855464099248444571744) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 130855037943876) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579283) (lf 14630838356) (lf 10671579283) (lf 10671579283)) (node (lf 136902151184567) (lf 119858981929014) (lf 136902151184567) (lf 136902151184567)) (node (lf 48933972254741) (lf 87970325725196) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 6125039683181291503624) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 8191102043237306908684) (lf 4630585349)) (node (lf 2617548835) (lf 139654620864632) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1026940575230492744) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 1103472079396962336) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647185) (lf 1116978478555529244) (lf 828753601639006240) (lf 647185)) (node (lf 1400995) (lf 9150395803058917769260) (lf 1400995) (lf 1400995)) (node (lf 5973352521) (lf 1117015860944044116) (lf 5973352521) (lf 5973352521)) (node (lf 130857051963562) (lf 1103486374122078256) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12147925125) (lf 105562176651328) (lf 8781623065464292442182) (lf 12147925125)) (node (lf 16174686353) (lf 8855337974269622157364) (lf 16174686353) (lf 16174686353)) (node (lf 7449862223) (lf 1144046262183395430) (lf 7449862223) (lf 7449862223)) (node (lf 1810621) (lf 130855843250256) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682651) (lf 14630436875) (lf 121506840682651) (lf 121506840682651)) (node (lf 12684976283) (lf 8265042170506912530496) (lf 12684976283) (lf 12684976283)) (node (lf 66526426882133) (lf 1103496267310956556) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260711) (lf 7305658325498614562824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3309929) (lf 5903633724897170210836) (lf 1105927)) (node (lf 15369281699) (lf 8412580074508629049372) (lf 15369281699) (lf 15369281699)) (node (lf 112713432342723) (lf 1144046260170129480) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859779) (lf 1103478676735262756) (lf 1859779) (lf 1859779))) (node (node (lf 1695919) (lf 1008900880973791243) (lf 891813892429758502) (lf 1695919)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211803272) (lf 136354072559702) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114718415) (lf 134703329247300) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805764233) (lf 918844284206678088) (lf 10805764233) (lf 10805764233)) (node (lf 99517816152213) (lf 1008905279020646452) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 16443375696) (lf 62128917192781) (lf 62128917192781)) (node (lf 3318163) (lf 7969624018563054534664) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 125358956404836) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 139650862317632) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 1103486372243030036) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375413) (lf 909828288926007304) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490069641) (lf 3187075) (lf 7453376399873705295892) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 1144026466007744540) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 1080983771027472460) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 1103478676869480486) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940557) (lf 98965106884660) (lf 7674737344151785357360) (lf 14026940557)) (node (lf 7449468967) (lf 1117012565899018284) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 139654620708950) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174940336) (lf 114361960628286) (lf 16174940336) (lf 16174940336))) (node (node (lf 972865490509791368) (lf 139651399090183) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107859607) (lf 8486529193584326639668) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353741) (lf 1103486371437723656) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162383) (lf 6272568599774962565128) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1080987063388209163) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117039) (lf 1144037463540105280) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826911) (lf 93468555034646) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 7674737322161552801800) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 7969930263337716285448) (lf 286725)) (node (lf 1318945) (lf 139653009899531) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8855473088855513284672) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195727) (lf 1103486372377247766) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 352267) (lf 98965106622475) (lf 828747003898052630) (lf 352267)) (node (lf 15503646887) (lf 1116978477548601372) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821735768159698950) (lf 9150593979034708475980) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 107763280150566) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027071633) (lf 119858847449099) (lf 909831590682116158) (lf 14027071633)) (node (lf 16040468655) (lf 8486529189186280128556) (lf 16040468655) (lf 16040468655)) (node (lf 1495239061920104460) (lf 1035953273251348580) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 1103490773510832196) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 112155823800331) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9150620987438333214772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178546321) (lf 1103496267042521096) (lf 132505178546321) (lf 132505178546321)) (node (lf 3326223) (lf 7453160220494521352200) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3490125) (lf 7453178237092054122508) (lf 1204363)) (node (lf 12953329821) (lf 1117019160754192486) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 1080973869248577608) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 12349292570) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 85770967367708) (lf 7674737329858134196246) (lf 112711552868493)) (node (lf 101166882275464) (lf 8486529180390187106332) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436416071) (lf 136347495612500) (lf 5436416071) (lf 5436416071)) (node (lf 1621361843396968520) (lf 1103490771766001706) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 7748434236364146507923) (lf 100064618528822) (lf 7969885257028256448574) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 8486367063997741006900) (lf 132503030849709) (lf 132503030849709)) (node (lf 990906280989720716) (lf 1144040764222521440) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144050661371723958) (lf 118760544075846) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1286173) (lf 125351037141003) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 1026940574022533174) (lf 12953526453) (lf 12953526453)) (node (lf 1531272257522401300) (lf 1103475376589717516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3473693) (lf 7231844327605877866504) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 891813890684928012) (lf 4630814725)) (node (lf 12013838499) (lf 1144008873821437980) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 8855446071655795523656) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764448) (lf 96767761055776) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1302673) (lf 810742499986800684) (lf 891813892027105312) (lf 1302673)) (node (lf 26941055082509) (lf 1144019870011621420) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 139653278367828) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114734831) (lf 108863462883376) (lf 17114734831) (lf 17114734831))) (node (node (lf 10256632915856606773254) (lf 119859652853771) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 8486421107193269551156) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 16442884116) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 5534653800828964536328) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521223348365) (lf 125351037157387) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466222563498) (lf 1144024269400375360) (lf 104466222563498) (lf 104466222563498)) (node (lf 66526963769429) (lf 122055186694156) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 8781397851398063046664) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3309935) (lf 7305631310497920057364) (lf 1122439)) (node (lf 12148056197) (lf 7527172387765978988572) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 1035940071327039564) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788370116) (lf 107763145932836) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 3288473613) (lf 1116987273641295883) (lf 7969849215037097885734) (lf 3288473613)) (node (lf 846773498580123788) (lf 1080958476085788716) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 1117015860944044118) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 134704134553680) (lf 1974385) (lf 1974385))) (node (node (lf 10805747849) (lf 119860189790219) (lf 10805747849) (lf 10805747849)) (node (lf 9002839869819446395028) (lf 139650057027636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298487312) (lf 1103464381204840456) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3547567) (lf 6124985639985762959368) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 131956026204272) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211759) (lf 1080969471202082880) (lf 35738356211759) (lf 35738356211759)) (node (lf 999920078253867162) (lf 1103492969312894996) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522869) (lf 7305766411889671651336) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 7305577262904345001996) (lf 548883)) (node (lf 10625612834976808796176) (lf 1035953267949748324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9371810785588483047582) (lf 1144046259633258560) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862815) (lf 1103496267982045206) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1400971) (lf 126452897726475) (lf 7305658333195195957270) (lf 1400971)) (node (lf 11208532105) (lf 1035913683047989276) (lf 11208532105) (lf 11208532105)) (node (lf 127007486173379) (lf 9150611993433217990732) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720617126) (lf 114360350015526) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1543675923) (lf 1035926879402246196) (lf 909834889216999492) (lf 1543675923)) (node (lf 12819226791) (lf 9150620983040286703660) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301387) (lf 1080990369036763238) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 1103496271069052996) (lf 1859763) (lf 1859763))) (node (node (lf 1270031589404983306) (lf 1026932874287022156) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653868811560468630) (lf 1144050656874528820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8855378520966094717072) (lf 122054918258696) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211543) (lf 5903651732698609958920) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3375445) (lf 7305631306099873546252) (lf 1597587)) (node (lf 123708011454621) (lf 1117024658043895920) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 1008916274136924232) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738332016672) (lf 1103492969715548186) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112711552966797) (lf 1026906486007955484) (lf 7305631313796454940698) (lf 112711552966797)) (node (lf 1342097980609806346) (lf 8855473069064303984668) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 4899528713) (lf 126458467762260) (lf 4899528713) (lf 4899528713)) (node (lf 16040878251) (lf 1103500667370799146) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801122309) (lf 1026920777309929483) (lf 7969930296323065118788) (lf 46732801122309)) (node (lf 11879686289) (lf 7527172400960118521908) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 8855473108646722584676) (lf 6376005711) (lf 6376005711)) (node (lf 136905708437720) (lf 1103500669518282826) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888187405) (lf 131948912214027) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581241) (lf 1144039661892304950) (lf 1581241) (lf 1581241)) (node (lf 52232641372183) (lf 12349177868) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211553) (lf 8191075019440519381000) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 7305793435686459179020) (lf 13221568645)) (node (lf 1351717) (lf 8855247889082935050268) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8855464086054305038408) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1103489671583268896) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433739) (lf 900814488306286603) (lf 7969885240535582031904) (lf 1433739)) (node (lf 1351104630041640972) (lf 9150485875051465343020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311039013061) (lf 1117024657037197396) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507192058063) (lf 114361021104176) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159251) (lf 1035933474257109003) (lf 12282159251) (lf 12282159251)) (node (lf 1466531) (lf 98961818550324) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 16443064362) (lf 16040714439) (lf 16040714439)) (node (lf 140203706269886) (lf 6272523563778688778248) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6936696433977169445004) (lf 131948912230411) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 104465551409306) (lf 105558888316992) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101272265) (lf 90169885884436) (lf 15101272265) (lf 15101272265)) (node (lf 3506477) (lf 7231916385199915925512) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122313) (lf 3252619) (lf 882806691967041556) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8855337961075482624028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1008918473160179788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 114360215797796) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 864790093561856052) (lf 7305703380186586021930) (lf 5435957257)) (node (lf 3288719399) (lf 1035922479141011500) (lf 3288719399) (lf 3288719399)) (node (lf 14698520779) (lf 1117018059967332438) (lf 14698520779) (lf 14698520779)) (node (lf 7583965233) (lf 134705074077790) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563844233) (lf 1026930675263766600) (lf 14563844233) (lf 14563844233)) (node (lf 34638307581975) (lf 1117012566435889204) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178595533) (lf 87970057289736) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260681) (lf 7453151213295266594824) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 17047437447) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 1026940574693621824) (lf 12953575607) (lf 12953575607)) (node (lf 15101305051) (lf 122055723565076) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 8191210127429340741640) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 7305586270103599759372) (lf 1138821)) (node (lf 10625756967207516209168) (lf 1117018061242564708) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926223028256) (lf 8486421118188385828936) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 1103503964563554326) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42334217805837) (lf 810733698323546123) (lf 909828289865531414) (lf 42334217805837)) (node (lf 12416589989) (lf 1026940572277702684) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177416278150) (lf 1144040762880344140) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121098343) (lf 1103512761730449446) (lf 8121098343) (lf 8121098343))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 972886383511928902) (lf 10403094675)) (node (lf 35737416622125) (lf 1144050656337657900) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301381) (lf 139654084640880) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007269) (lf 1103503967650562116) (lf 2007269) (lf 2007269))) (node (node (lf 10537361555) (lf 1117004865827602443) (lf 10537361555) (lf 10537361555)) (node (lf 136901614297269) (lf 900819986669961270) (lf 136901614297269) (lf 136901614297269)) (node (lf 14698569923) (lf 82472767504396) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 7453178234893030866952) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3490133) (lf 7305658327697637818380) (lf 872488965)) (node (lf 123708011454609) (lf 139654083993712) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 1117002666804428872) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 118757591285786) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7527046286980976582794) (lf 1035913683047514123) (lf 7305793443383040573466) (lf 7527046286980976582794)) (node (lf 11611234467) (lf 1144046257217339420) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 1026943867054456916) (lf 5973286981) (lf 5973286981)) (node (lf 15973761194) (lf 130853293113386) (lf 15973761194) (lf 15973761194))) (node (node (lf 12147925139) (lf 1116992772206690358) (lf 7969930297422576746566) (lf 12147925139)) (node (lf 132503030833297) (lf 8265042163909842763828) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731147) (lf 1144046262049177700) (lf 7449731147) (lf 7449731147)) (node (lf 136905573990584) (lf 1103500669920936016) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1279039888305586188) (lf 17046757460) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819341483) (lf 900825484228100160) (lf 12819341483) (lf 12819341483)) (node (lf 1777753) (lf 1103490769752735756) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 6494001586253917896712) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3506533) (lf 7969903243938975268876) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 8412535038512355262492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 9150620998433449492552) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892579) (lf 1103500666699710496) (lf 1892579) (lf 1892579))) (node (node (lf 1695879) (lf 94563637493771) (lf 7674737337554715590692) (lf 1695879)) (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 125358956118102) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718439) (lf 130853695766576) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805764245) (lf 1116998270033264704) (lf 10805764245) (lf 10805764245)) (node (lf 20669964308) (lf 1080962874132299828) (lf 20669964308) (lf 20669964308)) (node (lf 62127843434573) (lf 16443277380) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195139) (lf 7305541231908302716936) (lf 3195139) (lf 3195139))) (node (node (lf 8117414155484147122316) (lf 17046757462) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548445) (lf 1035933474257272896) (lf 1548445) (lf 1548445)) (node (lf 122610379350219) (lf 96766955749396) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 855785093397463048) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989884648439812) (lf 3449251) (lf 7305766418486741418004) (lf 1188989884648439812)) (node (lf 56628540203047) (lf 8486421093999130017820) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1117004865827684428) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 1103512761596231716) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 918833289090400308) (lf 972878686393663536) (lf 9731940489)) (node (lf 4228243499) (lf 1026940573351444524) (lf 4228243499) (lf 4228243499)) (node (lf 8043708269824413548682) (lf 139653412601942) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175186096) (lf 1103489673596534846) (lf 16175186096) (lf 16175186096))) (node (node (lf 14564139169) (lf 1080973870792310856) (lf 14564139169) (lf 14564139169)) (node (lf 1396149973036613654) (lf 8855446060660679245876) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 123709085556937) (lf 1103478674856214536) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 5682272789415183171592) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1026943869671735392) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 8486511185782886891584) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304989) (lf 1103473178237517846) (lf 15101304989) (lf 15101304989)) (node (lf 3326271) (lf 7969876220142187741192) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 6493947545257412608012) (lf 1138823)) (node (lf 12953329823) (lf 1080990361923141643) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 119860189888584) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144036915530023070) (lf 93468823470106) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 95117487743109) (lf 918820094950866972) (lf 1071957876451164182) (lf 95117487743109)) (node (lf 828759099600830600) (lf 8412724189696705167388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964805) (lf 123151745466452) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584129097) (lf 12349423658) (lf 7584129097) (lf 7584129097))) (node (node (lf 12013723795) (lf 139650056749067) (lf 972891881070067792) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 7379562419573154644020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990906280989769924) (lf 9150612004428334268512) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130743) (lf 1103492972668338246) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820755) (lf 14630420491) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515703) (lf 1026920777310175286) (lf 1515703) (lf 1515703)) (node (lf 186922882998340) (lf 1103472078054785036) (lf 186922882998340) (lf 186922882998340)) (node (lf 3277083) (lf 6272613635771236352008) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 7305676342096147333132) (lf 1409392645)) (node (lf 2885984291) (lf 8412490002516081475612) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1035947774485250120) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 1103473178908606496) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 647215) (lf 1116978477548142603) (lf 7305658338692754096160) (lf 647215)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 139653009899604) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 104465416306736) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 105558753935371) (lf 8191291228506517274698) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 9150485879449511854132) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027448523) (lf 1144050660229972070) (lf 14027448523) (lf 14027448523)) (node (lf 16376365244) (lf 1103503968992739416) (lf 16376365244) (lf 16376365244))) (node (node (lf 103914386186389) (lf 123154362794070) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819259563) (lf 8412616123096857378880) (lf 12819259563) (lf 12819259563)) (node (lf 53332287348809) (lf 114358605185036) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309863) (lf 7453232278088559411208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3342697) (lf 828744804740546580) (lf 73735)) (node (lf 125905692565667) (lf 8486367050803601473564) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571876035) (lf 1144050658216706120) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859747) (lf 96768029491236) (lf 1859747) (lf 1859747))) (node (node (lf 7600842271574581133446) (lf 1026915279751708683) (lf 909828290939273254) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 1144026467081486380) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 17047437398) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 13154844740) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416458903) (lf 918844284475113544) (lf 12416458903) (lf 12416458903)) (node (lf 103916265447573) (lf 1026919677798563892) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 16443441240) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 8190984947447971807240) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 125358956118027) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 119859653034048) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1103489670777962516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 936849886690279432) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646729) (lf 3219847) (lf 7674737328758622568468) (lf 1646729)) (node (lf 10847144912193109417990) (lf 85767679016988) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 1117012568046501964) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941383) (lf 96768163708966) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 98961684070411) (lf 7969885249331675054128) (lf 10805715081)) (node (lf 7449600047) (lf 139652607868972) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 1026943874973335648) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1103500668712976446) (lf 2023669) (lf 2023669))) (node (node (lf 972878685320429716) (lf 139651399606344) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642841255) (lf 8855464075059188760628) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 1103489669972656136) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211535) (lf 828744803935240200) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 1117015861950873696) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117023) (lf 8486529200181396406336) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690001999) (lf 1103478675795738646) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440961) (lf 7969885227341442498568) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 8191291192222633558024) (lf 548869)) (node (lf 53328528793629) (lf 139653010251872) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 9150620994035402981440) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862875) (lf 1103489670912180246) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 614411) (lf 112159246352395) (lf 7010456384819777716246) (lf 614411)) (node (lf 8486322024707295297670) (lf 139648446398492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113812943986883) (lf 1144037464345411660) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108016365720846502) (lf 1103490771497566246) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14027202705) (lf 1008905281906409524) (lf 972881985465417790) (lf 14027202705)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 1495237412451287052) (lf 1080989269525135460) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 108864805060676) (lf 2023635) (lf 2023635))) (node (node (lf 10404098780955983101962) (lf 112155958018059) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 1144040761269731380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132506252353681) (lf 1103500665089097736) (lf 132506252353681) (lf 132506252353681)) (node (lf 3195157) (lf 7674521149379438624776) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3178833) (lf 7969687071156861091852) (lf 1335435)) (node (lf 15100813469) (lf 139653412872294) (lf 15100813469) (lf 15100813469)) (node (lf 869299194305118384) (lf 1117002666804412488) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457315920) (lf 1103486372645683226) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95118293049477) (lf 85767678558219) (lf 7969885235038023893014) (lf 95118293049477)) (node (lf 101166882259080) (lf 8855464061865049227292) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453641) (lf 17046356052) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361844068073544) (lf 108863060230186) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 1220629) (lf 100061329932299) (lf 8191327250706466537534) (lf 1220629)) (node (lf 12953460911) (lf 8855301945472603127860) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 1103503967784779846) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 126452897726548) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 1080983769551077430) (lf 1515701) (lf 1515701)) (node (lf 52232775721031) (lf 1103478675124649996) (lf 52232775721031) (lf 52232775721031)) (node (lf 3490077) (lf 7305631303900850290696) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3342687) (lf 909828289194442764) (lf 9463472261)) (node (lf 15235063971) (lf 7084360458003596869660) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 9150593976835685220424) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 134702523744288) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433745) (lf 810742494416699403) (lf 936849888300892192) (lf 1433745)) (node (lf 11068262641749675245580) (lf 7527172396562072010796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 110514274869385) (lf 1080990361923141716) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194319) (lf 1103492971191943216) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256777031044682629126) (lf 1026926277217255488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499315) (lf 8855355988668131672116) (lf 1499315) (lf 1499315)) (node (lf 14966972619) (lf 16442982432) (lf 14966972619) (lf 14966972619)) (node (lf 140204243271902) (lf 5682227753418909384712) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 121506840682645) (lf 126452897726550) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466222563482) (lf 8486421113790339317824) (lf 104466222563482) (lf 104466222563482)) (node (lf 66526426865737) (lf 1103464382010146836) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391789) (lf 7305676339897124077576) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3342703) (lf 7969714097152671875092) (lf 1237127)) (node (lf 15369412773) (lf 900805693153017884) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 1080976068271833164) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788370084) (lf 1103490771363348516) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 5435957261) (lf 1116987274916986924) (lf 7674737338654227218470) (lf 5435957261)) (node (lf 846771849111306380) (lf 1116987273641623596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13893214411) (lf 139653009899606) (lf 13893214411) (lf 13893214411)) (node (lf 7584211025) (lf 13960151120) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416458901) (lf 119860190339144) (lf 12416458901) (lf 12416458901)) (node (lf 9002857884217955877012) (lf 1026940573888315444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901350691461298454544) (lf 82472499068936) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178761) (lf 828743704423596040) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 136354072682616) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 1116998268757917760) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253801626) (lf 1103500665894404116) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3359031) (lf 7453340364479616499720) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 7969660049559096819724) (lf 548899)) (node (lf 10625756950164884652048) (lf 1080989262411497483) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1581121) (lf 1144050657679835200) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 114359276273686) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 136348502523915) (lf 7969741119849947774998) (lf 1663115)) (node (lf 12416589991) (lf 1080949679992782876) (lf 12416589991) (lf 12416589991)) (node (lf 927851487757353094) (lf 1144039663368699980) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584145509) (lf 1103500667102363686) (lf 7584145509) (lf 7584145509))) (node (node (lf 1812111379) (lf 1035926877187244043) (lf 936856486981271620) (lf 1812111379)) (node (lf 16040452263) (lf 1144040760732860460) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 1117019166055792742) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 114362363281476) (lf 1728691) (lf 1728691))) (node (node (lf 87421711769747) (lf 1026932871938015243) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719541) (lf 7379562420672666271798) (lf 106115288719541) (lf 106115288719541)) (node (lf 8855446076609906966672) (lf 1103512759717183496) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227927) (lf 6125012661583527231496) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3391829) (lf 7674566187574735667212) (lf 1597603)) (node (lf 12953329809) (lf 1117024657037197323) (lf 12953329809) (lf 12953329809)) (node (lf 869298094524989600) (lf 1026930672914841672) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1585320401054597152) (lf 111061009776666) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 6346382602072256233604) (lf 1026906483658555403) (lf 7453205266386399789082) (lf 6346382602072256233604)) (node (lf 11745468587) (lf 9150620974244193681436) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852101) (lf 131956025983060) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040681643) (lf 118758665027626) (lf 16040681643) (lf 16040681643))) (node (node (lf 10182836931262867980292) (lf 1035927976698888203) (lf 7674755370644922777670) (lf 10182836931262867980292)) (node (lf 16174686381) (lf 900818887158333492) (lf 16174686381) (lf 16174686381)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437688) (lf 118760812511306) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1279039888305635348) (lf 136348502523988) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16711688377) (lf 1144040761403949110) (lf 16711688377) (lf 16711688377)) (node (lf 1540282755513507910) (lf 104463000387596) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3244321) (lf 7231862342004387381256) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 7453376395475658784780) (lf 10000375941)) (node (lf 55528894275619) (lf 9150395794262824747036) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412128323) (lf 9150611991234194735176) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876195) (lf 1103490771094913056) (lf 1876195) (lf 1876195))) (node (node (lf 1695883) (lf 918828891043889196) (lf 8781587015776552484896) (lf 1695883)) (node (lf 1351106279510409228) (lf 1144024268058198060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912455598217) (lf 139654083772500) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192058031) (lf 1103500667773452336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282224791) (lf 1080969472745799744) (lf 12282224791) (lf 12282224791)) (node (lf 1466515) (lf 1008905279020630068) (lf 1466515) (lf 1466515)) (node (lf 16040845519) (lf 16443113520) (lf 16040845519) (lf 16040845519)) (node (lf 1148553160883421374) (lf 6493884492663606050824) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8117288054694580748428) (lf 136348502523990) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581245) (lf 119859653017664) (lf 1581245) (lf 1581245)) (node (lf 16711950553) (lf 1103473178103300116) (lf 16711950553) (lf 16711950553)) (node (lf 3522861) (lf 7305703361494888349704) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1188959098322862084) (lf 3375481) (lf 891813891221798932) (lf 1188959098322862084)) (node (lf 1368103) (lf 9150485866255372320796) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 1026932871938097228) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1103500666968145956) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288604689) (lf 864790088797028363) (lf 7969786166841337839658) (lf 3288604689)) (node (lf 4228259887) (lf 1080958476085805100) (lf 4228259887) (lf 4228259887)) (node (lf 13893198019) (lf 139653278367830) (lf 13893198019) (lf 13893198019)) (node (lf 1657386792661942320) (lf 14899675230) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14564139157) (lf 1035937874518523976) (lf 14564139157) (lf 14564139157)) (node (lf 170428463505446) (lf 139652607934516) (lf 170428463505446) (lf 170428463505446)) (node (lf 123709085573321) (lf 1103472077786349576) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 7674512142180183867400) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 17047437323) (lf 10805829787) (lf 10805829787)) (node (lf 12953575599) (lf 1035947773948379200) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 1103512760522489876) (lf 14832853197) (lf 14832853197)) (node (lf 3162431) (lf 7305793433487435923464) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 7969669056758351577100) (lf 1204357)) (node (lf 10805829789) (lf 139653278367755) (lf 10805829789) (lf 10805829789)) (node (lf 1441187619047604256) (lf 9150503904843137646664) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144037465621479582) (lf 130851950936086) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 80999653353768227677749252) (lf 819740903148535836) (lf 936849887629803542) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 1035947771532460060) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177349128326) (lf 9150666036628746534988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584145481) (lf 130853024677926) (lf 7584145481) (lf 7584145481))) (node (node (lf 12013707411) (lf 1116991671687872523) (lf 999907981276201030) (lf 12013707411)) (node (lf 62126769446959) (lf 7379517383576880857140) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724033677) (lf 139654621511800) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 122058944790596) (lf 2007221) (lf 2007221))) (node (node (lf 120407060603027) (lf 9060401236) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526455) (lf 900819986804178998) (lf 12953526455) (lf 12953526455)) (node (lf 14698569875) (lf 1103466580496564236) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 7969687068957837836296) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 7453232280287582666764) (lf 1409359877)) (node (lf 8265006124671624773776) (lf 139654620831864) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5033746499) (lf 139651399204936) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 1103503964831989786) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7527046286980775231620) (lf 1080949681536499740) (lf 7674737332057157451802) (lf 7527046286980775231620)) (node (lf 1417387) (lf 1144050655263916060) (lf 1417387) (lf 1417387)) (node (lf 48933166948361) (lf 1035951066443415636) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973564586) (lf 134702523875376) (lf 15973564586) (lf 15973564586))) (node (node (lf 10537312389) (lf 139650190983179) (lf 8781587036667273412678) (lf 10537312389)) (node (lf 12953460881) (lf 8412616116499787612212) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 1144050660095754340) (lf 6375989319) (lf 6375989319)) (node (lf 2007261) (lf 118761215164496) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397525) (lf 17046339595) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819341467) (lf 900825484362317888) (lf 12819341467) (lf 12819341467)) (node (lf 53332287348821) (lf 108861046964236) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211559) (lf 828753600028393480) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 8191264172823892541452) (lf 13221666949)) (node (lf 11611185315) (lf 9150404801462079504412) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 1144040762611908680) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1103503965234642976) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433759) (lf 94567060389932) (lf 7969885242734605287460) (lf 1433759)) (node (lf 103915460059277) (lf 8486421102795223040044) (lf 103915460059277) (lf 103915460059277)) (node (lf 972888033719779464) (lf 126458467762262) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 134702926594110) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416376981) (lf 139650862735424) (lf 12416376981) (lf 12416376981)) (node (lf 169328347742228) (lf 1116991671688134708) (lf 169328347742228) (lf 169328347742228)) (node (lf 53331750395977) (lf 16443293766) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 7453115184498247565320) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 123159933149280) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559221) (lf 1080969471202066496) (lf 12953559221) (lf 12953559221)) (node (lf 122610379350171) (lf 134702523645972) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260721) (lf 882806691161735176) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1188989885118226438) (lf 3506553) (lf 7305793440084505690132) (lf 1188989885118226438)) (node (lf 10846928735012479320070) (lf 8855355975473992138780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47833655337027) (lf 139651667640396) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 130852890460196) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 918833285130780683) (lf 7305766433879904206896) (lf 10805715085)) (node (lf 7449468971) (lf 1035947772606201900) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 1117024657037197398) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 1103490773108179006) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14564139145) (lf 1117002667811340360) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091751) (lf 9150593965840568942644) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178579145) (lf 134702523547656) (lf 132505178579145) (lf 132505178579145)) (node (lf 3244301) (lf 5903633718300100444168) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1035951068658057312) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 8855446067257749012544) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832738461) (lf 91269531746326) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 7010456379322219577356) (lf 1204359)) (node (lf 15100813471) (lf 1080990363735162982) (lf 15100813471) (lf 15100813471)) (node (lf 106115691323553) (lf 1008916274136907848) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1103478676064174106) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787525) (lf 918820090991050763) (lf 8191210135125922136086) (lf 112709673787525)) (node (lf 101166882275492) (lf 8855446047466539712540) (lf 101166882275492) (lf 101166882275492)) (node (lf 4899528773) (lf 125351037157460) (lf 4899528773) (lf 4899528773)) (node (lf 8121000009) (lf 1103486373719425066) (lf 8121000009) (lf 8121000009))) (node (node (lf 14161207443) (lf 900819985864507399) (lf 999917876880851032) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 864790090139303988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 936861435992506508) (lf 1144039664710877280) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114783975) (lf 111063962566726) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698143899) (lf 123154362794068) (lf 14698143899) (lf 14698143899)) (node (lf 16711622839) (lf 1080963973643927606) (lf 16711622839) (lf 16711622839)) (node (lf 186922882998292) (lf 90169349013516) (lf 186922882998292) (lf 186922882998292)) (node (lf 3326235) (lf 6493974564656153624584) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 7969759128750899150860) (lf 2483134469)) (node (lf 2886000675) (lf 8486276978811053899804) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1080983770759037000) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 91270202834976) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81605370723245044590002182) (lf 1116978478823964700) (lf 7305703374689027883040) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 864785692092792876) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416009) (lf 1035953265466703956) (lf 5436416009) (lf 5436416009)) (node (lf 13503521126143398363182) (lf 1103489672657010736) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 810733704834072708) (lf 105562445086784) (lf 8781623070961850581072) (lf 810733704834072708)) (node (lf 12282405043) (lf 1144024268595068980) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 1144050660901060720) (lf 14027448519) (lf 14027448519)) (node (lf 140204310388959) (lf 122060286967896) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506572230805) (lf 123151745466379) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819259547) (lf 8486403099391829803072) (lf 12819259547) (lf 12819259547)) (node (lf 66526963769431) (lf 1103500665357533196) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162411) (lf 7674593206973476683784) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3211631) (lf 7305586274501646270484) (lf 188423)) (node (lf 12148121765) (lf 8855301932278463594524) (lf 12148121765) (lf 12148121765)) (node (lf 125907840311491) (lf 112155958083660) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 134702523777060) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 1035922479140667403) (lf 972878685722574886) (lf 1187857)) (node (lf 103915460010125) (lf 94563772039212) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175202411205714526218) (lf 1026943867054456918) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 140203773452495) (lf 134703463465030) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14563942551) (lf 109960223162440) (lf 14563942551) (lf 14563942551)) (node (lf 101716973625493) (lf 1035926877187522612) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192721) (lf 16443490398) (lf 62128917192721) (lf 62128917192721)) (node (lf 3449251) (lf 8781280757807751200776) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 126458468032614) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 1008911876090413120) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 107762072190996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 972878683709308936) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3416479) (lf 7969885233938512265236) (lf 1138699)) (node (lf 12282290339) (lf 1008892084881096732) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 139652608131148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941351) (lf 12349390886) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 98965106901044) (lf 7969930285327948841008) (lf 11879456905)) (node (lf 11879702699) (lf 8412724198492798189612) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 1080987070501879904) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 118760007204926) (lf 2007267) (lf 2007267))) (node (node (lf 972878684649324680) (lf 139651399090187) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015642841239) (lf 9150611980239078457396) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579089) (lf 1103490769484300296) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244303) (lf 7010438362724686807048) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 1117015860944044043) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 8855464081656258527296) (lf 12819292335) (lf 12819292335)) (node (lf 53332690001951) (lf 96767089967126) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506497) (lf 8191246156226359771144) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 286731) (lf 3211591) (lf 8191327221019652587528) (lf 286731)) (node (lf 53330676293663) (lf 1035953267681312868) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200551833775) (lf 1144040762075037760) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195679) (lf 107762206408726) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1155211) (lf 9060384779) (lf 8191048005539336503318) (lf 1155211)) (node (lf 11879637157) (lf 1008892084881113116) (lf 11879637157) (lf 11879637157)) (node (lf 127007083520195) (lf 8486529206778466173004) (lf 127007083520195) (lf 127007083520195)) (node (lf 1071983720075411622) (lf 1103492970520854566) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7674638256168252833928) (lf 1026919680147488820) (lf 999903583229689918) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 1144039661221216300) (lf 12819226795) (lf 12819226795)) (node (lf 1495239061920055308) (lf 1117018066544164964) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023603) (lf 1103492972534120516) (lf 2023603) (lf 2023603))) (node (node (lf 10404098780955983101962) (lf 119860458258443) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076626847213796245654) (lf 9150666023434607001652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609906966728) (lf 118756383326216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227925) (lf 7969669054559328321544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3211601) (lf 8781343810401557757964) (lf 1597579)) (node (lf 106113677893777) (lf 139653412601867) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194305118368) (lf 139651399188552) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585320401457315872) (lf 1103489671180615706) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 112710479093893) (lf 119857236639755) (lf 8191246163922941165590) (lf 112710479093893)) (node (lf 1400875) (lf 9150611967044938924060) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 123159932829780) (lf 5973286983) (lf 5973286983)) (node (lf 1621361844068057160) (lf 1103496269324222506) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 46732801122323) (lf 119858982346806) (lf 7674737355146901635140) (lf 46732801122323)) (node (lf 16174686383) (lf 9150449850652492824628) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 1144046261780742240) (lf 5436465227) (lf 5436465227)) (node (lf 25233924184) (lf 1103512763877933126) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143888236557) (lf 126450682986507) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 1117012566570106934) (lf 16711622837) (lf 16711622837)) (node (lf 52232775720983) (lf 96766418878476) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522845) (lf 7453205256490795139080) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 936849886958714892) (lf 10000343173)) (node (lf 11476983971) (lf 8412526031313100505116) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1144037464076976200) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976446263456) (lf 12349341728) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1695889) (lf 864785695515344940) (lf 972878685319921696) (lf 1695889)) (node (lf 1351106279510458404) (lf 981894681472860204) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311039013063) (lf 1117019159478976596) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175194287) (lf 111062486171696) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777044239291965446) (lf 1026926274868150283) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 9150503893848021368884) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 16443015204) (lf 16040714443) (lf 16040714443)) (node (lf 140204243271870) (lf 5903588682303826657288) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 103914654638221) (lf 126450683002891) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222497946) (lf 9150503900445091135552) (lf 104466222497946) (lf 104466222497946)) (node (lf 66526963769417) (lf 1103469879568367636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440941) (lf 7453250292487068925960) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3457393) (lf 7305658332095684329492) (lf 1368199)) (node (lf 15369281669) (lf 8265042150715703230492) (lf 15369281669) (lf 15369281669)) (node (lf 1026932878649893058) (lf 1117004865827668044) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1099004218327990436) (lf 1103492970386636836) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 2214731785) (lf 139649519812619) (lf 7969885243834116915238) (lf 2214731785)) (node (lf 846773498580074636) (lf 139649520140332) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120410282221763) (lf 1035953265466703958) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584210993) (lf 134704671424600) (lf 7584210993) (lf 7584210993))) (node (node (lf 14563942549) (lf 1008916276754251848) (lf 14563942549) (lf 14563942549)) (node (lf 9002857885867424645268) (lf 1035947773143072820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912858317001) (lf 1103466580228128776) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211529) (lf 7231790284410349322248) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 136354072559627) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 139650862334016) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 990912328639266970) (lf 118757188632596) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408183) (lf 7674701293364533772296) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 5682272791614206427148) (lf 77978150488493595035746308)) (node (lf 87046201075363972919820304) (lf 1080989264223535204) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 918844280784126024) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 1103500666028621846) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 774704900767711243) (lf 7969786155846221561878) (lf 1155085)) (node (lf 11879637129) (lf 1116978477548617756) (lf 11879637129) (lf 11879637129)) (node (lf 8486430125394151096454) (lf 8855473095452583051340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121016421) (lf 118758396592166) (lf 8121016421) (lf 8121016421))) (node (node (lf 1812127763) (lf 1080962875676033076) (lf 972885284000301124) (lf 1812127763)) (node (lf 16040583343) (lf 9150666019036560490540) (lf 16040583343) (lf 16040583343)) (node (lf 121509793849541) (lf 139653413552230) (lf 121509793849541) (lf 121509793849541)) (node (lf 1108019663920054450) (lf 1103500669115629636) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10671595675) (lf 1035940071326973963) (lf 10671595675) (lf 10671595675)) (node (lf 12416639157) (lf 8855301946572114755638) (lf 12416639157) (lf 12416639157)) (node (lf 8855446076609906933904) (lf 81373255860236) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3277079) (lf 828747002958528520) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7969714092754625363980) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1117024658312331376) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 1035937872303800392) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 114359544709146) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 7526974222789667537028) (lf 1026906486276390940) (lf 7969714100451206758426) (lf 7526974222789667537028)) (node (lf 11745468587) (lf 1144040759659118620) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 136354072559700) (lf 5436416069) (lf 5436416069)) (node (lf 15235375275) (lf 1103503965905731626) (lf 15235375275) (lf 15235375275))) (node (node (lf 10182981046450943836164) (lf 1080963975187660854) (lf 7969903275824812474438) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 900818887292551220) (lf 106114751766673) (lf 106114751766673)) (node (lf 5302214727) (lf 1144040764490956900) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 122059347443786) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279039888305635340) (lf 136347495596043) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711688377) (lf 9150666024534118629430) (lf 16711688377) (lf 16711688377)) (node (lf 1540282755513507862) (lf 1103489670241091596) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3277089) (lf 7453223270889304653832) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 7674737324360576057356) (lf 11074117765)) (node (lf 29140078338053) (lf 1144013271868014620) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 1144039663100264520) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 108862389141536) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302663) (lf 918828887084204043) (lf 7969759141945038684196) (lf 1302663)) (node (lf 103915728511147) (lf 918828887621337132) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311039013001) (lf 139654620708948) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203907735759) (lf 118759067680816) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100615985488019) (lf 1116998269764829248) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 1026919677798547508) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 2007224) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 7010393326728413020168) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939732) (lf 136347495612427) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548469) (lf 1008911876090396736) (lf 1548469) (lf 1548469)) (node (lf 16711885001) (lf 1103475377126588436) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 7453277314084833198088) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 936849887495585812) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 1144024266984456220) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 1035940071327055948) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 118758262374436) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436088337) (lf 900818890580885556) (lf 7674737340853250474026) (lf 5436088337)) (node (lf 7449485359) (lf 1116987273641639980) (lf 7449485359) (lf 7449485359)) (node (lf 14698537163) (lf 1080990361923141718) (lf 14698537163) (lf 14698537163)) (node (lf 132507191877809) (lf 134706147819630) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458889) (lf 1035937872303685643) (lf 12416458889) (lf 12416458889)) (node (lf 170428463505430) (lf 8412724202890844700724) (lf 170428463505430) (lf 170428463505430)) (node (lf 132505178595529) (lf 1103473177297993736) (lf 132505178595529) (lf 132505178595529)) (node (lf 3326217) (lf 7969660047360073564168) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 1026943869403299936) (lf 10805829783) (lf 10805829783)) (node (lf 12953575583) (lf 1117012567241195584) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 1103469879702585366) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 7453367386077380771848) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 6125012663782550487052) (lf 1335429)) (node (lf 106113677910173) (lf 139653278687332) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 1144026468960534600) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 1103469879971020826) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000833945388945089052676) (lf 864776899422322716) (lf 972878684648833046) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 1080983767806246940) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1144050658485141580) (lf 1646665) (lf 1646665)) (node (lf 8121016393) (lf 1103478677137915946) (lf 8121016393) (lf 8121016393))) (node (node (lf 14161191059) (lf 1116991672963498036) (lf 1071965575314260038) (lf 14161191059)) (node (lf 62126769446957) (lf 8412535051706494795828) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301325) (lf 8486529217773582450784) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114800375) (lf 1103512763743715396) (lf 17114800375) (lf 17114800375))) (node (node (lf 14698127515) (lf 9328836692) (lf 14698127515) (lf 14698127515)) (node (lf 12953526455) (lf 1144024268729286710) (lf 12953526455) (lf 12953526455)) (node (lf 119860928987282) (lf 1103469879031496716) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195163) (lf 8191047997842755108872) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7969741114352389636108) (lf 2483101701)) (node (lf 1335331) (lf 139654620708875) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1008926176720977992) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179297) (lf 130852219371546) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 253969) (lf 1080949679992307723) (lf 7969885237237047148570) (lf 253969)) (node (lf 1433771) (lf 7527082324569524437036) (lf 1433771) (lf 1433771)) (node (lf 4899512329) (lf 1080987063388209236) (lf 4899512329) (lf 4899512329)) (node (lf 15168258218) (lf 12349472816) (lf 15168258218) (lf 15168258218))) (node (node (lf 12147990677) (lf 900825487650652224) (lf 8191327255104513048646) (lf 12147990677)) (node (lf 16174817457) (lf 8486403092794760036404) (lf 16174817457) (lf 16174817457)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 1103512764549021776) (lf 2007229) (lf 2007229))) (node (node (lf 88521223397517) (lf 14630838358) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685041835) (lf 981894682815037504) (lf 12685041835) (lf 12685041835)) (node (lf 48934106603593) (lf 1103492968776024076) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 7231871349203642138632) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 8191327223218675843084) (lf 13221798021)) (node (lf 12148056227) (lf 7379562406379015110684) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 9150666034429723279432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 119858310512651) (lf 855785095410728998) (lf 1695903)) (node (lf 103915728511141) (lf 8855355984270085161004) (lf 103915728511141) (lf 103915728511141)) (node (lf 972891882211819656) (lf 131956025983062) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911023) (lf 12752191550) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563860629) (lf 139650862153739) (lf 14563860629) (lf 14563860629)) (node (lf 169328347742228) (lf 139650057011252) (lf 169328347742228) (lf 169328347742228)) (node (lf 62127843418185) (lf 16443326538) (lf 62127843418185) (lf 62127843418185)) (node (lf 3252619) (lf 7674476113383164837896) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 123159932829707) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1116998268757901376) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 12349243412) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 891813890416492552) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187977) (lf 3539321) (lf 7969876226739257507860) (lf 1187977)) (node (lf 10847144907794593103878) (lf 9150503880653881835548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 1026940575498928204) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407143526567) (lf 1103475378334548006) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 918833289358835764) (lf 7969849220534656024624) (lf 11879456909)) (node (lf 4228243495) (lf 1080983768879988780) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 139654083772502) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 111063425695806) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 828750302433935496) (lf 1117002668079775816) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091735) (lf 1144037462734798900) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 12349145096) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293453) (lf 6124994647185017716744) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 1035951066443415563) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117047) (lf 9150593972437638709312) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008927827197264028) (lf 1103475377260806166) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3375425) (lf 7453376393276635529224) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 7231817308207136849932) (lf 1335431)) (node (lf 123708011454623) (lf 1117019160485757030) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 1026930672914825288) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 96767358402586) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95118293082253) (lf 85770967351324) (lf 7305793441184017317910) (lf 95118293082253)) (node (lf 96768164659336) (lf 9150593952646429409308) (lf 96768164659336) (lf 96768164659336)) (node (lf 40136939708425) (lf 126450683002964) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098313) (lf 1103489672254357546) (lf 8121098313) (lf 8121098313))) (node (node (lf 12013756563) (lf 918834388602028086) (lf 1071978769453793374) (lf 12013756563)) (node (lf 11879702701) (lf 981890283963154484) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769868) (lf 8855473106447699329120) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114783927) (lf 1103496271203270726) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111123) (lf 123154631229524) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 1116992771199762486) (lf 16711622839) (lf 16711622839)) (node (lf 1531272257522401300) (lf 1103473177566429196) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3391773) (lf 828750301493461000) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 7969786150348663422988) (lf 2483200005)) (node (lf 11208532131) (lf 8855211860285916020764) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1117012567778066504) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 1103475377931894816) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187979) (lf 139648446816284) (lf 7674638256163890004000) (lf 1187979)) (node (lf 26941055131661) (lf 8486367059599694495788) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286921) (lf 1080989262411497556) (lf 5973286921) (lf 5973286921)) (node (lf 1648379043718479918) (lf 107763951239216) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1237015) (lf 105562176667712) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 981896881033019444) (lf 1482931) (lf 1482931)) (node (lf 14966989007) (lf 16442785800) (lf 14966989007) (lf 14966989007)) (node (lf 140204310388927) (lf 1103512765085892696) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386186381) (lf 123154631229526) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819194011) (lf 8855337980866691924032) (lf 12819194011) (lf 12819194011)) (node (lf 66526426882121) (lf 118756651761676) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 7969741112153366380552) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3244399) (lf 7305604288900155785236) (lf 319495)) (node (lf 11611185285) (lf 9150449837458353291292) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 1008918473160163404) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1103486373316771876) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 999900283486847014) (lf 1140957193)) (node (lf 846773498580123812) (lf 1008900880974118956) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1486229663507824650) (lf 1035951066443415638) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 140203773452463) (lf 13289062470) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14563860617) (lf 109960223178824) (lf 14563860617) (lf 14563860617)) (node (lf 9002857885867424759972) (lf 1080962874132316212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553310987325458780586000) (lf 1103458883646619656) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 126458467762187) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 1026926274868330560) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1103490770289606676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 999900281473581064) (lf 3473717) (lf 3473717)))) (node (node (node (lf 106507) (lf 3383707) (lf 8191246162823429537812) (lf 106507)) (node (lf 12282355879) (lf 1026906483659014172) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 8486511192379956658252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 1103486373450989606) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 98961818288139) (lf 8781623053369664536624) (lf 14026940553)) (node (lf 11879702695) (lf 8486511174787770613804) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920104516) (lf 1117015867520909408) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007251) (lf 1103503967247908926) (lf 2007251) (lf 2007251))) (node (node (lf 972878685320429704) (lf 139651399639112) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105015642742935) (lf 1144039661758087220) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 108860778528776) (lf 132506252353737) (lf 132506252353737)) (node (lf 3260687) (lf 7231799291609604079624) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 1117015862219309152) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 9150611986836148224064) (lf 12819292319) (lf 12819292319)) (node (lf 12913153249393488019486) (lf 134702523662358) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522881) (lf 7969903241739952013320) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p35246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213441e4833909a20ca411c84d10451e9642687a4904321a4410485190d221423fac7f510c921663fa885a908b1fd442248298fea20a2421c84310c5200e42188588f5f21843d7475390f61d4a3d8c87b10051d5643d87b0801f1d5400747538ea6003a3a7c74f001d01b6073805b00d9470e02f91c2a3a7043c02e91d2830b07640c251a7879e469a398c7110e6113ce04684f2816b021c05a40b1810e02c2332c7130cc90d8e38a836286cb1c541b2428580ce0a12247c069091d05460328150815f021c05740ad810e02b2059c0870165198e38986628cd31c4c33446678e26199a1b0c71506c10d9e38a836686bf1c541af472f8e221cba8a3c089228d068604481a0892301a4248449380d2124a926c7190e55460638a9180a2fb10fc8be424780ce091a8ffc30f23dd01b68ff806c830b020408681a50309492e32c802ea3d71f7c3e4c8690f91073607491ea8397073439c81ca86330bb4076840f063147e60f1805f06d647e2924c05b00d9491e31f858e892b01a424a524587a20f1a921c6c30e951fc642187f0a4831ce421250db8e0a1d22849d0db06d6424a40dc7f510351e5643c8794a47f01fc07182c3007a025291ec10b028548ee015846ea47307bc06d5237805a11ba91ac14b02451dfe0b481ce84ef017c13b40bd8efe02f2919c5cb0c9148c6082853d01b548be082922d8a7e036a915c32501b548a619380daa44f103c1055225900a1d92911c797100d48861cd8382a3870bc48e1521f900e204e43d8812a43b022c17e80da86670ccc06d51d9817a47640a2521b80ce0bfc06d52198962157a3c8c36b0f21485e0198098a42b1da43e0475781d214d43388756a42720942b0478381ee1be23bcc783017901c605e877910f21d9403847578956016c3ab52118ef202f2905c05b2415483e3b487d2a41b039c03ac05b00e9482e01b806ca413039c1758790a3c3016c8df51cd881e0c723ddc6210ac91e4602d879110861eec13a8009000647323c8c05b0eda1e448f047ef90c21fba903c78d0f31473e00780bd239e1d4a3e1c8430f85481606c858e901f1fd4407477b8ef602f2901c3030de148068fa8416a3ff47b410551fd80b6037c04a806f23f71da43ba51f9821e050a154c08305511dde3e188430eed479604380f705b247928fbc2310c9147d643887fa8ea31d4441447618ec220ca8f9c5910c4d21c643988708f031e0405e482d90fa20b28f8c5790de91e163c2887b0ecd47be2a080da8eb703cc3ad48678186032443347bd90f21ef23dbc86b0f6d47b63d6876990d61da28f5c05f006a01b23b9c87b0ee547068e0831aa3cb013c05647bf90f61efa404c05f23c91ece07182c306351d6e043804501591d6651e8a4904a22a8a023c045008e074a3a8c0bd0eb61e0a002c7b30f761d443ac8765101a00123bec77d01791d5e05e87790efa1d443ab8765101200160028070a3d321ac40451e78f76210c40651e5847a09da8f1c4350b56120a8f0c06d0002050a8efc09506321f463b9887b0fa1477604691db8a76036a8ebd1d701791e36435878ca3b31e34435877ca3af1dfc8c181428faf1d643eb4005800a11fa3c4c8790f11475602e803701ce46fe03680bd237e1d923cdc8610f3547268e487b2a3a707840a151d190f21eca3cbc87b0f2d201643c8804a39f21ec3bd47b98f36218440b478f8f1e21843dc51cd828601b48e5c789239321e43b251c790f61e128e2c7590f75470e11e8274a38302f43e791bf90f21de2433c04d01591d7e3af8866a37b09948c547eb8d921d1a3b1c7630fd546ee136836ca3731c5c396c711075a1cb23b0c76110e946de05085228fb721f43ed51af8e2a46ba8dac311082146ce0818234a36311e42d651af867a0d828d6c0d90c3146ae388872ca3530914017487f88260dbc3fbc7f70fcb21fc3f251a78e220cfc1d48360a34b20b443e88468fbb0824209475d8fba104c3ae87faa34701ec26b51a18bda1cea8cfc711075a1cba8cec7a1105f21cc417519b8e2e1d1a395c7110e5520de43f8836a3331e848cbc8730fb9453637e914ca32b17b4275851aa32718942c8c87110e621222c3c587018e16428c8c5b70b35463e00a802b08d1090e1218241079146361f883c4a2b310fc8ac518b8e2a0e841ea835e991332248c5868d0d3232428c5cc950d1e323a644cc8b19121a4c6435189a312400c2518ffaa31312e42538ff8a30f0f441e447ed90f21fb28c2c3d70e751236034848ca30721843c75181879e0cfc1af517f819a034c017424584860914387517d80d2150c246517b8e2e18428bcc3d1161d45de37886f9060645d62a680daa2e717c428f517183e6184a398c7190e6145be2938562a2db00ac21d843d027a0d64387484190f221028b5c5f10a4545a606080cf04691cce2e48732a2cf1c4439951658e221c5c39751638a7e163a8b0c0d50469457e210915d82020cea8adc3030dc14566046854309e5455e31e873aa2ab18c439d51538e2a09943345151811a10e48a846158a7a01a42608437091d184630a80d70c214546284853b09e5453e2fa83df0e7545361ec914b8bea1cea8a4c5f10e7515b62b6858101b5451e09081a0a28b451465b85b919c145162de85c31941091e12383050509450e8a185bd0b7e2ee28a1cbb50b8e2f728a0c317058d44fe2ab855b1905) (ReplayFast.packedGroup 6 0x10b24fbc86f0e4d277e423882d0b39271e328864f005d269e2de8726931f170c2ce859b024a112c0ea85231167080c2a7862c86670c8c199488b87a21cea0d7ca1b111627dc97181af0e0a4bd20d7c9df035e22cc44589f725c628244b7c1970bc506be4d38a1b111627dc042807f035e153c2bf857912de263c2278501103e20bc8c889c694431b4406d41af911627dc50492e3010201fc3228641040616cc97b81af25e61e843a488710e2e1c9c51052f79436222c4fb92e30df64bd63618744a5e7222c4fb8a0925c6277c978d2d10bc547d639391f508254bbe114821901b54bb62d98726a5d70c5c16452e38c0a277a50dc88b13ee28244ef86051436178437f87050e121d2496bc6b71a970ecc39d4a1b94364b5c4c789a7111627dc30292e30e921d143568d4aa5d304a40d84d4b8102020c6a592d11c354b8e44589f70c0a021403f8717138e28842dc872710de2074281854f0aae19042e5896ea5af222c4fb860525ae4b7627585e0a5af13ac44589f70c0a179438287490dfe4b461da873a941317ac4ef494b87c2104a496c6fd0d61237615a86b29117222c040807f01064b8c4ef892d1296237439d86ff0e221c044d38a210b864b7496a88b3032e36542f18e19078a3884718860f0c1a0c1c968890d82da073a46ec07f01064b5c1e883cf0f46237448687c90596092c1288a091aaf1934332492da5c6277c4968085079a0fc439d87490e0246342ee8d56a5cb0ad41e152e3a5ca4b8c45952e5a5ca252c96a87a31042277c042807f0bda263c97085031436153c973c6c30de14b964968081010a0fc43a489df0baa174c71652e38bde277a970c08500fe4b6a96fc32908494b768e287a0a5b7156428152d98e820f1296ac08100fe4b4a496c9c70e2e28842de86fb010201fc496894b0e4e21bc3cf89df25ae1cec2f792d4a5af020403f83d325ab22cc969c209035d24b64e38717144216f438f86fb0e0e0fc44ef892d010a0f348c683c30e76175c0cb819d033e091c4598151134e424c393886f105a167409483a3121947164388726901b14fc2c280da800f017c40691e9238a1df40038276a5a3021c07a80daa16317b42f3509d886e130c246508780a202ba842d08503c24272842d087210a07a4858508783ce078c0f59086a51f040c947509d83ca078c84e52cf886a12ac966522d83e6040c91647f1807203a425b806e8f03194c35843e785da103c3c087f107cd4b3623f92cba44a01ba964c5eb0be2068400a80aea58f011405752c58112182430280db003a0682961c5cb0c8d4b0620781dd00d94afe1cd8150a57b079c1b58142a5771d94037524b806e01ba89dd2750dc144c632d924aa25b14fc30c45298a5214ac29a912c8a5344ec29491308ceb19d433d870e8f8308f417882ab0f821edc1b591c2a5730c0419d52b78886110438752b587ba0d7a959c5f10a35440e1b5810b23861e3c0a15093a126440a958d1df08d11086210873aa55f14f424752ad898e124a955c6cf0e894aa611c920b239209d2953c7032355479e8f38278a54b0cf41af52a380ca07ec06d525585e24952950c41f0e754a7e01984b109fa01bc8fd8096a53b20a42b247f78fee104294dc6d90e894a663268662a52f1b0c35a5295821e061a946c40b07a64a3291cc065247147e63c691f8a52713d404b526981be49a2948c2f50ef94a3e31c8234a51b0d141e4528b87de036a944c30103fe48ba8bac1ff22e94a1e37092858ca61ada941c43108f94a0636280daa4ff04440a851ff83f601948ff527d841a025c3b987aaa4f7477c236526d8a9a49b28bac30f22e949e62a48492a4ef193435b51e7a3ce12023c3c7870ee949d63298688a4e747b41065271886e49be2a4848ca4db1d0c92f477785821dda935c53d24c54136338904ca4d300cc92452678a7a1232932c3510fb61fe42085263886e1232930c43708d1484e4089212a4bf0c3c3705207828a481c0c3525d8d6e193432d826aa4b710dc24a5255847a495290ad215055149663cd8186a4af152c21b848ea4ab1ef415552538a7a1252928c57f0df120962ba86f88abf20942af524f809e03d416e81c7015948f63a1830f081548c6014811b06c209aa8a6c45f229a198a90cc30f01b50e2608781d907121dc290bc76900e948463b49248a41303e428a80b0a3fb10dc2364777807a08ec04a87770551478e2f88234a3bf10f421d870ea2db038c01e82c322d90e263ca818687030e043838388a3ab09ec8e6d1e708fd45b603f91de90fb01548b6475785d61d5a002c061000921ee0ed91d490f303ac90c47bb8a561eea439c2ed239921ae29891e290d301fc8fe486583b648f2431c069246121860ed920890b701fc90b47338e221cca039c05b00e501be02d806e84eb017c13a409980fe02620c3c081030d062e040818a88ff018423f409580fe025223ec06108f9120e03084828903018424041898102062213cc05f04f109ee02f827a828b01740a2414780ba051a0a1c05d0285137604284dc89bf021426f409780fe025a426c55909fd0aae04182aa89c30214270483b90e620ea3f4c8730fd1207643e881c8f8b21f43e2479f90fa1e7a007c86b001d1e1e4358786902321e4908474f90f21d3a400c87910211ffe40087fe8fc720043f147cd90021f323d3c8010f4d212e426884a907b)) (q (ReplayFast.packedGroup 6 0x3feaa15c61d28654cfe88e942b267d50ee24e8ff0a67f5134a1890ab092e034c060806700c605b480190071f7e163c338943b267e2692a26c49700c650c4a25d4231fb951263258664940f1a5c34e8a06a88f17d4a1e544580c60a7aa21c8b90412253aa20c16d1fb521ee042887aa87f0bdc3c8543981a6033c0608069226e44cc345858ea86350e4a1890ab00d212ac25f943f02da0594865543f82da039c25b84bf092e034c0608069225244cc2c484f50a2a414401992490ece1dcc04b81a3003a0044a1ec3a5027950e62559438a877034c067868aa87301a46f0468ba8021862343c68b0e061a1aa1bc033237d50c60349431095641b2a18d43102ce50d6034942ea8674474a15542f897e50baa18c06500c650940bf542f8956444aa14c4b7095644220ddc01d002206ec1e7813ca6b300cc9ac80968f0f06ac3c350ab897a50a2815c3d10159408681090ab035240aa810c1ab034a4082a16c4eb0d6150ae2e385bb139950a6251942780c601a46bf5425892e508e88e85d0a8031c74a005421a43e1372a0fc4970ba1507621a84dca837033c00e93db03415066470891304a22842a0bc86f0fb60d42a0ac36b23ad3e2ea0a8f4703523e2aa0ac1ab034a3d123c3c0970f0e04baa09c06900c6128c7eb532780d2018c2518f68a59b0e749934003801a000c96654058c261ec61e9940488af115c3d88766a8230f5c198842ca81f17b451343998e360e648d5540da4161d941398810a8170ec48b3496792ce16d42e0895e92cf259c2db89baa01301a403190090ce63fea907d20f063544761d8911ca80f01a40328063200e3e242d48ffca23b501ca05806500d2019c88e91152132437c2d4872f0e3219c44e2540b81a6033c39787170c31502606980c123421622a03c3b127f24ea406780d30c32173ca03897b144a11e44e9540780d2445299bc3df266d50162f78197039d500e188829ea80301a403386c90d154ffe1e7873aa7fb0f3421453fb8bde1cea9fcc71727ef0ec48d553f58c961a229f9c71723554fc635686af0d05001e1758006800b001413b487f83c2078c43f53ef87a20f129f6ca890b7a2a6a9f5c23927d30be413b53e78a96123a9f2c6530d714f8e36a86530d054f8628893df887213ca421c71f0e8d1af626e86bd108620629eec0ad01624f6e1e9914aa7b307ac17d83e8a7af111c38753d580aa11ba08ec11d02a14f4e41787faa6730f3499c53d18e2e1caa9e7c3cd0e754f3636493cb8e3a1d12929c4d524a613629e4c59f278f20d49e2c7e306a94f0e2f98644a6830e449a053c18e3e0fdc3a453bf83e24d5a9dec1d1039e013405853bb89d614829dcc64b0cc5208e4118852a6331994331805726314ede22d8463005d48ee00a923aa76b014405a5285811a022c9425311a62221529d9c7db06a94ec6046808b24ed4ebe38e86d30e8d4eb603d82a4a757023404587030d6d1fae38e87eaa7531c648d553a7819a032404680890e0a1c5c30c85e8a72717c49c953a584a20d529d1c23108594e66046808b24ee021c013801327314e86419859aa73f17d428f539d88aa166a9cdc6c10de54e462f59390a733148428f857308d94e5e094939586a61f8c9c7c8770e4d40761eb808701160cc4171501787b2021c044938ea01f403c80b836b20394e4e04680870af2147a9c8c08d011218142f2538f8be608ac0e8538d8b3a4e2e1a993898fc620d29c3c54f09ad4b3e29792cea70b02340459296a7070dbc393876310ed4e0614a842c944f1c54513537f8b1e147a9bec087011217cc11281d0a6f7008c0648150a6f30f5c99753778d861bd2817c1a9205d4dd698d83df015d4dce30c80c30b194dc6297843509064dbe90f84e0a6db04142c6474f80be08e43a7536b810a14c4408536985ee07ac3be536781c603b47a350058c3e188c802436782720d9a9b2c10126c707c406d536182024d7e0f980daa6bb152c2494c518d3a1a646284c4b8d261a5c3478c4a93174d5c06d8089079125669ae895908a6262a9aec455089e25aa9adc67f05094a560f09294a6b348443ba4095a3f60252949c0df00664a3c31c858903464a4a9abc08b060e036a9aac5ef03a51e1625a859900de1e1409741c98c66072411a53538ea61d9a8ecc05d23b1481e0f09206a6a308f4154534f80ae00ba11dc23b05820aa29a6c65526971c843875349865e0f5c05182e2a68f0ba411d82bd05514d1629b866d08fd0c76374831ca68707d408c815088e3150c2385341867a0f741b0533f93be189299ec0f701614cee8cb87faa6730fac1a283c2a66f17d405581d4a6674ccc21653358b9a459a999d2890c914cc62da859ca65f0ca4216532d875a459a995c13706c14ca612e835ea64f1c6c8d5532588be198a991c44b0b354c86183840aa63f1534370531d81f21632238c43f091d119e233801908e14c6e07c80b0a63310e423453178e564c563818664a62720d4988c7e306a14c3e19f83c8a61b1154282530b905a166a984c3a306cd4c1e0cb81d2a60b0cdc3795303820219040f99176a60315fc324443b8e1219943318057087611a2513c3d50e7506be0d78a26a5ff0ad48c352fd8b724bee971859ca5f3193435852f78456109a96ec5ed25b925be2f7896e8b2318b42c88726a5eb194401752f380f61362971c833143721d43934a09866e) (q (ReplayFast.packedGroup 6 0x12f47b44845837605b400343e78376001c1298497108a05b431d8069289a1cec31f80210022418c1f3846890f70f4c0d043e780c601a47b4806520ba07a427a85090a2a15e483c900b010a14c443d905f00c601a47b480e700ca4174033906701a2030402c83cd07a20ed419d907320d20dac1f34845800e125c0dd835b876217420ddc497289a112c00385b304a601a4010801106b62114234846d0a12259c83689b703761cea4dbc0630bf2019c2f289990542092c13285a3278e24024b3c845092e094c25580630042004423485091fb213d421a806300ca3dec0338fb50a6a0164435c671284221aa49fc81309b92116031893f108a12ac7ed4845927e1294a0947938f2617fe42285fe927f018c0348fd7097a44421adc497000e094c0348021002211a42f885130bda24fc1ad906d2222059c4ea8621218524fe0318021002211a42f685130be23f6c7b2816713aa18847cf435b892e008400884690bda144c1298065094a42542d589b6800f125c0108011000e0d6c49f8967286201a403189df1fae12d488449df8952126c7ea4967927e0d6c003849700d2018c7ee91132866127c887493f800e125c010801d002224fc2f885f308d2259ca1e89de8ec31d842cd4967803a00444b3813d0752517c50cc9950b8a27324b3c06900c6259c7b484b520e9259e254849b1ecd24fe1ad8007092e034c060806500c6162428985f5127e277c4b38179075e45a24efc06900c63dbc83e849f20ed24fe003849706b6034c06085890e6a1ce4a04941b0a2e17d428984f50a9e094c0328063003a00440b2813d07520e8c4b38a19127e16ac7c3849f214124fe4dd8995114624fc4ef9009841218b24b3c49712ce517c4ca4a1980d2018c7fd90cb20a242dc43dc0e726b10d6e00382530bf2125c0348021003a004450c900910f60594430835b210244cc2589129288e11a2840c49700d201944b384bb2146169c4ca487b82ca191a003c2cf000e12ac43d507f897e4292802c4bf21f521ee003825310f6401483f85f9097e01a4840907c800314d402c81e90b56222407482eb102247643b28001249141fe25584bf092e034c060858900d2019c032805921f64294873841f01d207a417585090a2a44bc828936b00661d949245005a86a001e0348063200a41fc43d825321aa001c0b284a700d2019403190f0800f125c06980c10b1201a4033806500c601647e88ffb1f0e3efc29a81e9093a19c47f985090a2a3ffc7ac886b01c6001a86ac2530bf241fc840c1650c8541fe0348063210121ee034806310f641fc840cf69094e3dba83fc87b095601a425f907ca01301a4804907f20fa12ec83d507f89521294840500980d2018c9938f6890f7094c1678069201250bc2fc849701a6030414981650c86163c2c486ef095601a40338065083e142425f90d5219642948739139225e14e417c887aa01317e424b80d3018201a4032806320fe0594321858f0dde40247fd90f19f023e942d3861f1375402603380690d0e019403184a71f0e3efc80485ab138941fe0348063200b3f5c2538fdc943301a4a208a190952129488d4a19a22612ec888486180d2018c25591888eab47ec905441f896e12fc894441989563c8425a8f0286b717e4034806500c63e947fd90051f02169c4dd42cf859e12aca2c42cf80d2018c8c4425386b612aca03835b00d23d8483f940706b6516c067806900ce0194318863928c2444c85290e721963c8407381db0e76094c87d82eb10c21e441b49123083248f43798687227219bc3738a1884a701a420f829321aa00dc034806721ce034406092490eca1d9c8e8875504a60cec37791390cde4faa129c23905760b3c12990f10d2220261788808a8c312fc1ad545f8b7e16dc4d6545d94560c5c4a7545b80d212fc89b545980d23d82a2bc1e70f210d6ea03806900c60d6c8c45453804200442f88468a88301a40318fd71fba12847ed435ba0fe501ca20806500c618e41ad817ea88b019ca22435ba80e01a4031835b28a651567fd849d1fe5514e1ad806900c6514625384b31fd91a2e6c284a71af90d6e83f868b280e510424b801d002251348aa835b07a604f2a27c06700c6500a46ac9c9127e0c5c46a544d80420044389846ca88301a40319007094e3ff2a19c021002250c62898468a80f41fc3458063280e50c431a816d1fbd50c63459407286650c2a1cc197068a0f124acc959130211444d0543380c6128ca205431a80e50cc3455407a0fe1a2c03494070c6a05b425e942589564442a03c069095605b488a507fa84a41fa99fc49d1fa941fe83f84ab267e44744fd9431092e034c06780c100d2018c4dd94070c3250042c79188a86701a4031816d1fad41fe99f94330a9e44744fd806900c626742e2941f20fd50ce99f911d13f6125c4ce85c50ba2125c88e89fb287250c634b89f4a85700840088468a0ff3fec7b0c4bd097e44ca345c06900c63d847b4868b097a41ea345cf61267e018c0348f6920fe125c06980cf018212fc83e8635223a27ec2c786970d1627d27b0c4ab1ec14d660d39358a64f3dbc2508f6c9ec3018c7b880651ebe3d9499f93271ec205cc7b784a10b523db431c89baa64f018c7b88065040605e4a128635264e3db299fc49700c61874a18911d28564cfc2e88f6ea67f50ac30e943100d2018c99f8fd702da) (ReplayFast.packedGroup 6 0x3d160e68143083640143d681bf140e05cc003849701a603040318f452042162429087350bea17b4a0d8f8b204a44742d588a2a04b507c20d50218c761cec03187131af614844ac4f458a5e042c03380631e8a18d47b38d891ad235bc6b98fad83d216ac07682eb23b13d1624b80d30182162428b8f449e9724fc23b4f4580c6408439d478b8e2217420dfc78b010a018c0df850d110b12747f741bf837e125c06980c100c616244428f67110e113c6bd478b80fe018c24e8f50837f020403f808300c606fc7a283b91e9506fe04080850182018c00881bf26ea14347c944778f1611dc3bd47ada00a094a3d4c7ad0f521e34408847788ee0512503d0050836050c0e6825300c640847ec86ef00ce01a434383b1065a0a4c1d2866900c6127450394191f593f6624b80d30182163c31d8fd8a04312746bd501381a203041d5833a9fb3034406092a10e760f4419d4fd380c612747d146bd85f21af2727d44d2025286e4ea852f086a1dc63b8880109b928660d581a52049106e0e684ab083607342d4814307622862430c3b113991e462868f508837001c092806500c605e40e6886100c6019c7df8143000e1e4420d8fe906d60e5c1d182231242225409488e88f23018c0e680cf0182001c3c88235092e034c2c48a1b1b0a393a7c7c4170c5a1e4e42587fc8f23042c031861d0c72401c0f485350b561e4c167426f8e0a1c341c5414380c640140a194131fb5050e0319005039a4cfc003806300ca40147bd810b00ce3ed46ba81cd205613d428485131fb214bc21a893f0f164af40a18fd303c24b447c74143a00a018c00380651ef6125c0e68791021605142d485ab2895003e01d807f0216076c4ea80e10eea1dc43c6800f102209bc0a147918f22001c092806500c64082815c007024a125c06980c100ca018c2c48791204318fc0be501381a6030400885150b124dd4a29873aa00b12ac0e64f6d8042004428c8468908b14bca0e4791800e0494211c06500c605da167c1e90b5605120e6c069284e0734a148423284e001c03481cd1dba0b3c01a849701a6030425e91110c7e162427a85130a2a410c06f92490ece1dcc04b81a3279e45a2211d42700d250bc0e6c2cf284e01a42119013200a404c24b8f6d289a0b3c0039427039a01a424b80d3018200444228f610b124dd48ab41cda042125c0348f61206640ec25f80e901a6033c060806900ce01648738791225e0bac0e6841b0eca1d9c3b99293205644da81dc021002214242345033897e4142815c1e926d54086034806520fd404e0b982cea01707a40a14f6f85d603a4a2b4f6d859e509c0348173083d3dae18b84168f2303a4034806700ca4294873912305d6515a211c79108450f9e25b83e6884701a424b80210022108c0b98469083d3da614986648847108c50d806901a2033c06081731ec21cec7b482350af20f448af4f698846286c727c3d30e75286e06780c10bea478a422cf610a2a107a3c8c49700d251341adc4b71e050b760f3943e859f0b3c0348e4e859f3da43c882dd284e001c034911100ca01a485181db01ce00d424b82cf108a18741ad479185ba509c00380e7018201a403380650022068c0d581a51ed24394851904f216a076c05682bb0f22479416890d321de482c11c82f124291e4603280692146019c87290f9143607343c8876522421ef41df935121dd3da625e94269ec7008400885ed08d13d7e2f6851e943701a417582f705e243d41df90ea907b16b441e8a1a8f0f069494a438983b6039c42241bf818200440df902a85bb0b740ed806500d2077c8539427000e018c09283890c6a05e21c4c06500d2039c01a849701a603042c484f5096e427c92485150ece404c3b989d485bb509c00380e7006a125c06980cf018201a400e8f5f0b1213d416e8f630f0e1cec2fa85ed0a26068481084b700d20194825909f21660e244ea4787824a125c03480650e261cd4a268e091e0636cc0ea810b03561e1c22988aa9ec7034c06084970b1201a428a85170e761c4478184b50ba23c8216ec2dd092e034c0608f5f0b1213d4a13800701ce00d403492490ece1dcc4ea8db485bb1cdc06980c1092e3d7c2c780111ec60b749ee4f638e6e03040089445065a4f727afd427000e039c01a8f631ebd3d9e31d873a9ec748443d64f5f8c3a509c00380e700d2019c032820d03563d7c819902120263d8c1da83b92092440c81d4f63819e068c00e8069000e509c7af9021034217ac0d580691b661cea7afc1a5034601a406780c1003a004405785f10a2a3d7c7b181a11ece3c0c39d4f6781820044057850d0be201a425a8f670dfe3c8431a85e09ecf03040089149015d3d8e0348e290e753d7e06081a3002240aa4eac1ab13a91d4e041823d0ea5277e01d89d581c2025a2ffc5ff0ef1259e0d5927c84a701a403181bb936e3fb42578ff8800f094c0dd806900c6001c99f8fd6800f094c003806900c6259c0b68f6892cf001c0dd825312cd26de251943a92b3125c4ac496780c612740b68f6690d70074008813c908b49cc9244253896e094a3a8c2c301310f9e25e912684a701a40dd84ab2212001c0b690748377125c010801108d206ec003816d0ea2094c1f384ab00c613d429a806700ca01647b68f5f1ec614247b5843510d51d4625183e68ac71d442b143e780d2018c1f3884520f6)))) (q (q (ReplayFast.packedGroup 6 0x1c4ba4937800e24daa09cc591a721a4469954078f26105a9f5c5b90b8633722bbc57701b548069008726a7d316f464e53c98b6a33aa9e3c21501b54d9e2009366931f17d44378875105a212c4c753bb86661bd29b3c71f0e99111e2239366a76716e42e28c30a733117c9dc538d8896198a9c5c38526eb07d408c81a0a6e74e242ce53698496112c33353678872198a875c3f121d54d96094935b841206ca9acc8330b414d469e3859ca6830ffc1c2533f8b7a171c60c533ba76621ba993c12904124c9a995c129264f0d4c99d8416a5a303c490952c98df61cea963c5470de94b1697185a2a543170c2d14f4d9e9a05fa94fc7110e7502e62da8129041202e4998529388be199a947c5790df149ce02b8522a47b11842915231a7164cc290ac1292719482e9e99330a40f16e49cb51e38b864e5a8ebc20923e9466623282690ccd46362ba845f09a5462655881291995457e0f680daa2731aec379511b84c2199a477c00711dd443e2e085c31899440e2e185b5139943e61308664a1eb04a49e450f1800e25720d6c209035943be03d8178a1d71ab43a5508186520f5c84050d58e2e1d22865c113027942ce1048c08a15f17042e185b5186542ae094938b0b45429e0f68234a1430cb437c509f9ade0dac6b150818756109283fc5c30b6a2d8283ec5c10b862cea83cc1112461025e0708096863b03c418e507780be4da283ac0e7041941ce29f93728ea307e4962403d807a1d423a9c05f0ea526de25589b6883f12ac20f506983ca062a82fc5ed277531463478c50839307cc0e4505d86024d92825c10f240d41262f992c881cb039494f42a985e60aa23ddc0ef0f7521ce076887290d300cc4344fc38bde3f0a4ddc527137525660fc8958837f07e40df503b87ba4caa35ec0f70d79275601d89d4a06717c49cc502f861a4d6a815c1ff2479409607c9374a04307cc947486580ba219242dc0df10b540161e6918c9fb304dc9a04fd3809e09aa7e5c67300053f0e0cb85e49f6f065c7d9c5e30e1a0f227d6c54d1f530c2406d4fa7a3320d4a7d1c5590c493e8638383c29f3b09441654f9b8a0a207e40f882f0b353e66041807f04a23e4e1658f8b8f8e3db68cb83509ecf0d141c14f618e321cb27aec3f10e8d3d5e1fb88429ea30cfc1e783c49e9b49fc0c04f4b81f202ca002c2bd0631000e00180049e9315340ff87430c2d3d1e029813c9433286481790ae9c9f1a6c34a869f1a59359632586829897312c8c44a69966a307c0948a68989712ac7b04c49998e11546484a1b8d1a1a6c34c8c52940f31346258c48812b00cc04a41478f1e051a4efc0f3258d195e32b802e937710cc27b84dc92cf102c1e683c8812b037c04a924892b315142ee8616910b0ea48d547b58cb213a435847ad847e0a123d4c2b505bd1e4611183d9084d1af6168847780a202b223ac475133a16f44ca44758b8616e44dd441b8ce64fa20e6c5f503a9001e0e684ab00c6001c0328d64828706dc05740b9905a211c31640978076259a007c7b504ed001e0e680070286106c80280b908ea128c0b9849700ce018c02c802100221af404b8fbd1f52003c27a8468812f1af424b944d02e6018c02c942b09ea144c04b8fd90dde1cec23b800f1ad511de03380690d0e018c7cc8fc3035619b41e988b0812f00ec0338063012e3e6450d8fba812f023c24b806300b2003c7ce8fa726ce0bac2978435012e07a47d586352845025e02c800f0076023c03f810b00c6475c23b836b0ee61d4c7d080971f360efc7c5400f807601fc08581db01c2003c4ea46bd82e6042c24b806700c601643c88e4f28563d547a38f4909ea0214297843503b61af47a680ed05d63d2a35ec4350a5e125ca1584f500c6019c7278f49289a3f6437186ef0ce21af47ae4791892e018c7ab8f6d289a40ac39d44758172125c010801108ea11a23c3c6c10d0d11d624b841b017240ec802814302e6001c08581cd00ce018c02c84f50a221e443c390ab1f7a3ea40ed81ab01c2277c007c7750ee61e3423b8145017611d40074787a00a073403187868f23018c03f878789463d5a0dfc5dd034102e6802841b028605cc003810b039a125c06980c100ce018c02c8a070f5a06fc3c38fd303b602e42c484f50a1a12747db8fcb1ea20bac07681ab13be1dcc23b40b982e606fc7e987910216187431a87a90862010405c8959110a3d163898f668173076c03184f50a1a3d1405c853512ce3d6a7a2c06700c601647a28fb3001e3d327a2c1db0216019c03180ed12ce3d247d68f5a910b0304008937520411ea60ed806700c63edc7e58ff505d603b42d5853523b11e4624e810b092e034c060806700c601647db8fa31f963f8417581db01da103c3d48211041618740d587910b111e1e0e6841b200a1eb40df8a07028605cc003810b00ce018c02c8787110a14bc24e8fb71f463f2c7f082eb03b603b4a0a488580c622123c3c1cd083640143d681bf140e050c0b980070216019c03180591e8a3e9c7dd8fef1f9e076c218804101da0bac23b87970ea63f1c1df87871f253d160a181cd083640143d68a07000e14bc7a2902520571cdc060801107a24f72812c739037e05cc085849701a6030403380630a42162431a90251f6e3f2c7fa82eb0b563e8c0ed80ed23b1409639c852120430ed409280631f16072c44f844f1135) (ReplayFast.packedGroup 6 0x170c62350c7a20a43cc20790c6ab6b1c8c38755b38be64a7aad8c115022e1c3a9e3c221278d56be2fa8520ab5b17bc2f055ab8c9a43e28c2c5552b55446e2ca85e29f670f7c32682b50d66461488d81970bde3ecc1e3830f0e8607fc946511bab52446a608c55b29c23042ad5c44f0b8244aaad4c2b507be02ac13082e4a5171cfc38751858e2656a488d87130bea461288dc2b50c9a1adc3598547223613ca1f6c3ed251556a62f79184ab4f0044010806300d211bc26a4c99976616fc5e54c1b983617142dc8c28983732642df8c1aab4b4d0c0bc55a384a23db67b687c7058d56869a181ceab3f1a3c34c8b80ab3b065c2f3559b818a030c2055599961609445c1559784960a6aacac6410c9218249775593889253d22b1c5270ac5564621b8490ab1f2e1c34d8b3aab1b1a4469b558b8afe135a504c3a114115626180840aab0f4f343f5958708062032ac3d3cd0d921fac30486f708065212ac2cb892b0752245885581aaca0d7aab9c4552ae555fe2e59300aafb18144b7557b961e09445c343938e360e4c8d555798b961362409c813104d172638c85c8aaef031c30d557587a610140c783c4aae7114c60a55718ae648caa76c40329da0f0aab7c57b0ad2036aab6c44b09a94fa69f593e8aad716f45ad46578caa195aab4c07b0541559e0cb83c4a92b0e54a4a4add8b7a170c56e556584ae098c01755638e420a0c32a84870d115586205830f06161a1aaafc5bd194955761d58a08aab71b249e686f325121bc2aacc3390b061bdaa6fd4df01b5555e2e7872aaaab029c0e655538b6a4e72aa8c45318d1553e3fc8f6aaa9b112c330554b862e4992aa4c7cd10a9551e09a80a703a555168cd854d21a9550e0aa815b039d24762a286128aef159c2bb437380be0dcc48e5541874e4fcaa4ec6630cca132ca4e553f8b9e4f42a80d5010bcd54f606b8588aa774db408280d9067554e61329537874a4602a9ac0d70b1954ce1d2903a959315645645531875a2822a97c5590aaa2efaa96d50b2a5701440e95529a76e198aa93c2890d11549638391aaa6430f2499083c4aa47118c333490d82e62432328c02d0ca1548617e83c2aa3f092c166551d818e18628c8c44f2321546e19a8428aa331b3c2b786f0aa2f1a2414584d4aa2b17e43a44c6b8b7231aaa89c3ab030131762de8c5caa23170422785550b36543e27f950d904220c28c9d1930e4d542e0e781d301ea02c2a84c017005a11a2a83c04b053d4d2e389864b2695540e1338668a6ff32142278c46a67f32ec2e38c26a0fb41f459d8b750b822d5283ed33f20fa171c596533f966617145a650af810e023405f80cd26fd006e044801b29f130ae61590af267e540a328c0290b2e1942a82d4f5078530aea838c2b2a09541e64d8cb90b7e30728dbc103236d541662285b719c5540e65185bb184954062a28618a9fb018c03480c101a653f2a7fc427052610a2a7ec58d09a553ee599869f16e553e61e283c7011653d2a7bc08901160f1a8b8c54d22e153d61a5834d005d53ce044808703a553c611081d501e605e2a1dd43b29d153be1f88426a9db0c243a354eb8a9a1d1aa74c3f10e91539e386870508020e12a72c7130e751946389834b0ca21c3aa71c289235553862ac855518792b262aa8ac8a9bf089c214547b8e4251eaa6ec6890d0a536e2a5848ca9870a9ca6154d987c21d763ae8350a9af0f843a554d5868a10041e254d3868a10041e154d182520d4aa67c71327b5533609292fca94f156404985029b3b024c6ce50eb879a43aca5354cb862e094493254c9836a0682a63c04d015953161048626a9870f841e354c1897212cc2539126a97f1c2c1e151f3a3e61c9aa5ec09325a552ee32882590cc952e6328825b0cc952de8be8686a96b0d141fe83c2a9671c441a2871b0e1d4e861a283ca90a74e8442951b78bea46daa58c05708d93d9e1418f66a95f16e467254ad8a161bc2a55c5b309ad52a637d86fd0d05529e1f88fa0a94b173c8b354a38b9e4cb2a50c19d080a436c2f1549f8b6e4dcaa4ec2930df1526e101894aa933170c5b852f58cd2199423292f4a36b0f848da5497a7d232caa4ac33708492d2e2de8b4aa927082420b5203a4061be2a48c721070d523e1258664a91b16d461a4c2b8b721714615548b8bbe1c3aa44c251290f505c39354858672036aa33c3d3032e519aa41c5790c8948a619c9228a90315d4378547f8b722d62a3ec5790de151ee1419220a6231c5c3a2482384a24c4433045058a0a208c33045c98b921caaa3cc04f016951de12883509f6f17bc1e98fb6a7af11149eb547584a211549ac8356a8e75124a38c687050e1bdaa37c3cd253d51b68f18d1ca8d746ac14686f2a8d315fc37854678bc6519637f873aa8c7151c06d546188aa50c2a2fc3cd068a0fac1e24f678e423d9aa2dc04f015d29ee2de8a7aa78b4f1442a5459865a0b7aa2bc5c325f5514e29d8640a89b092c1a8544b854a277c17352c78a764b1aa23c595033e178a3b0c7610e4d510622a9432a8771c1c802543580f60a7aa19c12928630d4c9acd3590fc150be200871f0e914f269e48d1a87770eec387511b8872446a7d0cfa10e9150ae2dc8a86a8530d141ff83c2a84f0f0c0fb81a0a84704a40d8941fa33a4cc259cc6990d3a2ce2a0ec6990d3a29aaa0dc0d708155066003897aa82b)) (q (ReplayFast.packedGroup 6 0x19c031889f0aa20f841e983c5032e26624c0c311053524be4ce8205127224dc3938875109621bc416891f80d2018c443cf630b351546a01841086e3065c139c3d30789094e29b82392399081610289eb040a267412982730b7a274a139c0d3019e081430c83712176094a102c27306e2094c37d899d01a6033c23a82050c261cf43a08887123e1c7c3828551111313ac85845518e4e21d442580c1002202bc31286270a9e22249ca85511136156437888b4923f17549e748898a9e247c2ac86f1125d221e38387052b3a1774802455180ce01940d281ab201d08161398253133a08144cc85c30e4e21d4425862704060eaca774205a8761c7c1398371133a094c382888912de17b42eb84750e4e21bc43a87db105a212c7da8625040a221ca6888a2840b189c44f82050aa1221e00880c1015e4cc42cd8129113613f427b90548aa3189431380ef00220304057806700c6221c44f892113020d4c0d58551290e40e4a068f5a84e7094c83390e7211609ca7dac71d0e0a25bc45894d1134922263828881a1d617822aec96f110109ce38f871d133a019c0318889138a248c00384750e4e21bc43a882d109626541d59645139258ec139862d040653ba139c1e9028a460c3b5852b0aba476413980751f6958ee085859ca1cf274c129899d0b7a27ac2fc837121771c144b788bf272a04a44d950678756591a415c99d00ca018c4d99331024a04a40bb8223117d0dc647e899d20ce246412985bd0e4e21b43f2908b10561c7c1b888e8905720dc2de882b0b61422e03485ab07563b7a833c253133a23f42de872710ea212c437882d00ca018c47c93310c4e0494101964a90571c74338890a84a7094c48987171231094eb2682532c761c7c49989cd2c7226b4206899d00d2019c032882b21ce422c2e88141092e419c86c482b80d20eac85d9331105620dc2d8836b07e2440285dc06500c604940948177044622e2833c06900c6019c7dc816d02e6419c85d81290256039c10591ed00dd593612989cd2c9a58ec2d5965100ce01946fa56518e3a287c03286730756594439f8e14aca326b4032801d00221e4445c813d0252416ab27ca1f00ce0194338908cac9b094c4e69639133a26b4b2688470c4e594441a87e306a6080c03280632c9d5946101806500c64cc4b27c1252c9559360328063105a4cc409281291172088cb25c3ab02ed58ee1298a34a813112c2a784d09ec758ec31242538e2e4cb42e789eb0df625ec9e786fb00d2018c39c8f632812094c4db83e6ac8b019c031833705454e1e0348063270d280610189fb8b8647ca4fac3ab02fd27be09485a2933b2804033899d13ea01a43698686933b59144fd868f13de11d4393886f105a19344ce56498e161c0c1c352bb806e1d3c95d564780ca3802b22d3f91401590e36192f8ac830cc4379499d8cc6112c4ce84750b354b961e892e4ac7f01a40338686ac7b237415a94beac77112c2a784d2ac7311d44d685b513f558de9e7902a863b0bbc18e45298bf214a2ad7c0ab2b5d28261ea8a08ab3b17bcace47a987a21ea201ec0e30079072607a81c8a23717bc88d5635879e5762b0fc71b073e587aa06c05f281921fe0ec887ea39b19cc8e6841aac67076caeb5631896200e40374321865e0c8406d55c18bd65702b17c26128914ca61ed9328ac5b1c7436f8746ac570a04342562981fe3d32b13d55b0fd5589633194bb276d588e1ed873aac431c5cb0fc5cd0e5d587602a8468868705441a18360ac3717349e856198c161912b0bc10323dd28863a3830929da0f1c08f81a0882b0c5c20a46cf8d9e2882b0ac4252c270c0c9b055ed87f60fe406d55c18c0a1912a77c3cd29dd0f76af683dd04ca0e94ae05611810e0234290560f811202342f35455883e515289bd1370956401ab06c14b070d582e14c8c4aac131c143838122ac0f1194a81401b87a6022404580c901964a3400d56058e420a0ca6e560381e602c2b00c17103a957fe67c8c5b0b6e333a882c3d9220957f61c082870cca1c2c3818384abf71e5c3b355f983964d0c0bb55f781921862afac5b9186957ce33e870eabe305b40b582a2a4c3512432582832bde099c93045898a761622af7c7210d1157b6389864d0cca0f4c39d85ef21da092c8798d15290e2db2af5c1f1039557a6017819329f1579e0f89320abcb0cf49a64c998d8e577c37a4bb5993216e42e28bb4a1db0f4c88250d1970a1a5c59e50cf8d821aca81fc08901160f223fac08d0fe940f60ff83c4a06340c4876903f05824342818d031057a0b0c81e5031a0620afc86755e3a25a179288dc1952235578630c85e4abbf0bf418186b2abbb4c6497c553d818654f2aedc0570cc5576619f8360a6771c9c99d8b6c8feb10e401747f38d7e1fd43f955d782160512aeac64d0d661adc362844709e514a62988528aba7111427955938e1a1c2cac955d18e12179aabbc0c32aed573e2bc931aab9b06442f155cb8d824be2adec6f92b7a1bcaae4c14d0401571e39095bb0e1d571617f8684ab87128c25e8fd6ab831994385835e86830d041a1802eab770d1cadd520980a248222e0cacb1602170457255bf83fa05faadec5410b1156ee1a4802eab7314fc2c4533f936616d44e9418d831a04c410a81caa20b17cc39d50f3a20a43cc99f55b781564e7a882cc5b199e170469450f38b8a) (q (ReplayFast.packedGroup 6 0x5856378963b0de555160f981ed2875466e1f8954521aa466c1e6961529dd596e32986d30d65596614196578da6194c38e8684acab0f5c1fb92deaca70fc421256518da61a0ab09c54d2c25593e2758fc2ac9b15342a28780a07b07e481e564b8bda1782b23c05b00ba01847c0516d881e0bb48b656458d322a8ab1fd00f07ee210c215822d0d9d58ee98892892335580e2f585f3034157960229602a917013c98d41bfa9160f2208fc2b5078e0f0c385811f037e1ada867c653219d55e608981170bc54a961c792a4a56715e495955158d821e02a29c08b0612585aa15c5c3290d440639b8735039d435e880867121ad503617b827aa3ab139c22450a98ce20bdc8ea4fcb8a6e3f2a22bc039086613ec22b906581be01ba830c53d092540a6af687489c2f190408186429b2f365c70b81ab1b29365e0d481a51b2d407e80f81a9034a40a280fd01f035642a2806d00d20c2069c83247d59426239412889168eef0bcc3bb420f841e1ebc3ea5409821e0512a01c64d2bbe48ba9c4c40d00d94d4e2a293dea67f129c7c0446b887a11aa7cac4a709563e5298ec1050b15000e3388002a5b30bdc4085219898249aa8edc4350a5e11fa873c0c301ae162a56cc7d710e5003e178800e95af43641b5910095ab150c21f8494801f1d4c0074ad38bd618142f14acf8c06514c2f04ab78d8a4862468d1db119b2b644668ad70d322b4c3498ad511a2192c333824b159e439ca438ab6a5a703a4907806ea3b3092ca434adb861a1eb2466d1db15b2234456790e7156e521c12588cd0cd22b4a466d1db15b22b6c34788cd15a923468ed91d915b1233646688d12c4d2b4611183d92ab92b3e56891db15b216e456752c78b66521a909c05704d5476e1d891daa1cf439c56c83a723b74fcc56d50e7a1ce2b543478ad322a647662258acf239a2b42845c3a5211547362dc8760a1cf233446890e715a61a6456b962715b5467e1a0802f02660d821b2c3cf06c9439e1329448a17715fcabc508b84ca52ec8a9866506c610f402a8133005d419e2f7929ea0c7151427950598e2a579282ac6530d0940e696386c50d61403e10d83f508553ed619487a89eeb13c42f04a7da85629f27b1c3cd078e10a40f696169c7b19fc26a4d6b80ae1fd2512c50d2639207e2da881f109927ae0f680890206476a038c05b00e1061e01a810d034a039c0c395fb00dd27960f485a72bad2776297843508f9276630f81df20e926662868f4b015e013c3d44785806a1e124c0c6d32c7d250632686b2925f1b0c37949198d861aca480c3112b2d23ce101841d2a2a189a44bd3d1025522369c49330910f019c03182a090570f84a8a47dd84d60a7a102c0e900dd04ae48c812b040a274c3ee85b302da05cc4d9899d0e4e21bc4169331025222fc3d889ea8fbb16cc393886f105a20ac393886f0fb6019c032806312aa0d449ca824b024a05dc10189812401154612582a084e3194c46e4205946a04ac2e7941882570194031812b02fa04ac032806302f2080c10283b114690816003897b13a6267403480630b7a1c9c4378875105a212c2ae89b28257274c092803f133a0194031801d00224cfc4d9813d266220cc4168875108e04ac0bf82030fba189a095c0d3019e186406883d30e4e28d48cf839f13d6102c4b78127832e1c341e2403f824e1c5c4ce933f007d049e01f8475007e58e44e6403f840a033c060803f024e447409582710aa2221c11a4551a23a267404c871f1266019c2a888872885220e38387051105221e383870513ca220e0cb896f07a64b622d7c5ef032e0f4c48645518c4e2124427883b0ffe16bc209836b1c7909c601f8127223a28d2095c03f024e44744e64127807e049c4e6871713a5049e2a8803f146a1c7c48982050e3a287c4f285f90e0a220c44385ab08f6593c4ce806700ca05cc0b689ad1bea505424b8933111a0194031805904e2225c7ba9059024e04ac9a98072912f25bca214887840a00fc4898705133a007400889ad12de45a409e8069288622e40949062910726744f285f900d2220c4b7944322d2430a441c0650b5638023eec06900ca444c2d590968aa301a403387170e322894003897b0b9e0ec4889867121b902664a7871712a900fe102803f11d615442fc870512824e5449c812912de225a01fc03f013227ac38e872710de20b43ed870313ba0d4412589990b36112c333868f13b115762cd94090c5900fe4ce8551013200fc104872710de1f6c1a8824b105a1c0c2ae88bf0e3a22c444f859b0896199c3bdc68f1155157638285f912dd00fe2a88099133a1c9c43b87ff0826105c17681eb0e0a17e4437879f0aba21d4425800700c60164316852b01e220443b29487272a00fc0378d6b1aee05cc6c3455da5aa157204cc5510bf2267438280591106221c47788e9092e1c9c437887510ee1e7c42587ff123223f42fe85fb12021f741f083e312de2244104862d240203c43bd8773123e060c96981ad007623cc27a92131ed60262479c8f30ab2490c487491f8e0e1c142f1873907891f764b787dd1121221e38f89188aa32674393887510961c9403280630aa223bc9ca81250c4e174410181788aa326743938875109621bc4168551123e23e22a8c99d0e4e21d4425886f105a01a40318887133a24bc39388751096531443787db06a2092c43b87ff0e0e) (ReplayFast.packedGroup 6 0x62a048d3b101210aa632587190d12538ca24409181220aa41ce8a130906288c03d89770d3628bc26e87970d921a1c14786f28f2f01ec4bb80cb0192021c009808b004a102c1e68337203a5994987955d11ca09ac4ff8171206216ec4e844dd8fd628e2241c69100f625da1cec0cb0192022c04493f9076246ac383839c86f70234044870506f64e9a240c61906f717ac2f342a9a59a28e4045808906f50246045808901220aa41bdc40127410aa61bd809181225a3c15480cb0192022c044823b0e160e764b383ca85530aa43388a0b14464f44338839d0b9e25c21cec69b270a2872154c0230192032c0128285055205447bb42a981960094142808d1f7610d429780891f1a043c0f0818b0f3a206c270423b811a022c35b40918196032404580892ca2024411d87070e42259a11dc0912ca2032c064808b011249d411d86830e160aa211dd65104760334065808d01164a1a11dc0912ca2032c064808b011208ec385896706f74b3451c423b89020e7411d80912ca25a3c0648013004a1a24241837b2ac240749878f610faa09ac4e885ab1f61120e04586890122594406580c901120aa2240c0912ca2032c064808d0116022424184810bd1120eb2880912bee032c064808d011602242f585e709031c14384870d0d120aa6141896684775944335968f019a03240468087004e004c11d82a91e863e0c30c84811efe40cc2374481886a14bc24e84fb284211fa1ced6512d2d0aa60489651019a032404680230112054430c861b06fe17acae895ee847708ec04880c90046054404680890e420ddc1bf95ef0e1217a48d589e8847719acb47808d004e004c7c48f830a6a10d411d84dd102a47a423f8497093a11b47bf423b811a3e0c0438f43004e004c27a84fb08de3dfa048d6512d1e0184046808700fa022c044969f073a4dec4ad8481210a08ec7b98f431ef23e247c18535086a13841798819102e206c3e1879b0ef241a40c4809100120aa2240d697019a032430c808d011602242f585e70e1a0f2a11dc39d27524dec4ad81e70cd60184046808700fa022c044823b20023d6c7cb8fc90a5e0bcc240880723d21e5c3be929501c206a47d581651ee112060469001086a14bc013801308fe125c24e846d1fe908ee0f3866b011a009c009808b0a6a16ac7a78fc705e608ec24184810862125c2368fee847702340458fc7010e3d5429a806100fa201c8f487bf0efa08ec0718faf05263f3a7a7c66b26e1256e335808d1fca256c7be93711fd5256e0468fe5010e3d3c38c8027002657dc2e4872b08da18d44db8fe10a3a13ec4ad55f7819a57da9b8c5ab26e10e7638c839d2d355a7eb288a38ad3b022c0449698a5bf0f5c96f569b85061a243858382a48b022c0449244ad330f341e3530f811602241e7930eaca31c743299650ad1f4a14b475697819a032430d56958e324fdab47d68f2d2a5a461d89690ad2b284c3468a2f2d274e1451c5691a75646aab47ca2307623f5ab46c3d105a20c041e481f701b5537e1ef94dead1700bc0cf94f8ad13138c30185e0ad0f193401582b5069a237493b91870a8e067c2795685856a0f443d482e501ee02baaa4c2cd2a921982b41c30f0d655a062a3925e90b747ec42d5679acf22d52b3fc4a51cc959f638987152cf7567c5bc869316f559e622a8b46acef03ac0748ec884f308e413c56758a8a1534358421380de47b410954df8642537ab39c22b0c8559c615a933884ef0bac13b4a67983a04a4533566f8a2a119a912d22500e559b6288846eacc3135426b96610a2a421ab35c7130e221c545be8129154d58c60759630acd3009c24a566584625572b31c12914d9443e54f8129197141f63888c2a8b831c54388907d0e2617041288cc1221e346ab2fc5c50b8e32cab15c71323f9589e38987111982332c34d8c24a6031c4c38891019982332c3468cc6a03f1c4c80f90bb8d261a6465e501f8e26338665f868f19892a1e2e18a8092c32ab43468ab08d9b16cc09287130dfa1bec388871512c22d8465189d119d627340948a8f0d9a01ecb358215150e33d43468cf119c24f1c24484d72c2e1a0a670c6fd0df60a0436b8684950f1c4403d966b139a274454393c7064e1bcc3688cf8950f15bc378854b09ad09fe193827f05451b3638889cd0e2633ac4e885b30e6a1bf437d8c2b18660894348869b0c8619248808cf119ea07e440682810d9a1a124b0c7132cd21714543895f12c230b434c868f186230bcb138c34950f0494b3485c30b3216cc39a87130e6e42ec03d8ce1030205e41cd9343039e2a1c3218c9b2ae207f40a88015247602bc80f8a8d0d322a22670c7132cd2170c38a8ce10d324fac5ad822502522a22670cce116be08940948a8ca17759a42e185b326021cd4389807b2c5615fc112822f043a42ec32084d72cbe45dc21b8013272611bab15c7130dfa1bec66e89bf133a2a1c34782150442337cb31856f2cca58ac06d53018b8616cc092873526022a1c03d966ba20206040bc839b268559a63898c9d132e265434c868f1942327cb138ca4a6071cd42bf925126064c02b33c7350e6e4f1c06d80f703a959963669616acc7480c37886cb278d598607c80f309ad326e39a858116b308bc3244a878e2a2a1c5ac81291935597e38a8995114604a447e565d8b52169c7924f57a782584c7ab563b8d86))))) (q (q (q (ReplayFast.packedGroup 6 0x479a7f0d1cb00e93f3e32986ad0d093f2633f8fc78a9612527e2c1fb02a13ef61ed91ae890307fc3a186ad0902186a07ec06301fa036a7ddc1dd05da20427dcc08305e61df213dd1c904f53ec62a087430c6a18627d7d1df269d3eae00482749f4b05341c2441b8ce614dc8f487b708fe003420d420f8632103c0ee820e9f2f0ce437c80ff05493e4638f84011f1b1b0c3a3449989323fcc252912a8933126424f90029f131eb41524f8597b22fe42e18c0c8a2f0f4428b4f839ae6103c6bc4f7f97ae297c0948b2685c3005c05782e09efb17bcae64f738bea146a6f8ce6d1be239947b98dc89ef310c49a24f778c124aaa7b9c5a90d993dc602b846e9eab01443898f549eb7015409e4f55887259b27a7c713002e48da3eac7d505c93d260f092589e4f1c442b7857118552eb62d485a51c2528ce7048f211bbe597436649b7936e19bc3388f26936f3a4c3368e84902f05b46ba47c18292048a3dcc0512c551e6625184bd1af91d560ce8f508c5f1c6423ec6c120a9002e005847c8a2f461c0fb83c28a1f0874321443d81f2145cadc42d58c2e205c06d4189a7ee062451782d50c6a502a16dd5df0d8e1bca16ac7050a7e45ec30c953d03f222220c4c71105aa1cec37881890e561c1c3628a2f05b617ac81e861a85b70b540c4872b0e0e1bc43628a2f05af40f430c42d594661bc436292030df2062439593ab26c21c6c3838705145e1c4439c86492c6e45ec30c81f90bce1ab41e541898b9a0b5494c81890df217e45178611232a16cc5178c47184e305c62784550b3620c441a882d10a21f8c423866104960cb419b83b1159a2f0c8d59477298a1c1c59e92b514dd0b5637886c524061be451982db05aa07e4a4242d58de21b1437c8a2f05aa173430c82d70e7217b42338d57207a0a4ca9242d78de228bc16b82d483131bc436092790df228cc517850f0eaa0b6c0c480fd22ee07e431782d483131bc43609279031228bc3cc81ff087a12ac2518fe70df2480c3aa8f4f1f7a19c41b592cd17591e6637886f90eaa0b6c36292031466521221ec43d0de21b0493c81890956128c7c2443d8de21d5416d86c5240628cc51781fd01b655dc21e86188eab1bc43609279031226dc37c86f10d8249e40c48299093a128c886450fac16459a16dc013004e4ec423641898de21b1490186f9146628bc048818901fa036c0fc850f05b618be14a8d57053246ac382888908cd0b6e317817505b518bea6091290ac712bc899450f85aa502a16dd109095e444216ac5cd0c21062651986f10d8a480c37c809126c21b0451786e318960b547fc8fa5095e03bc7f68189253e143c308861d2aee186c7a7917503ae07f40fc8fb91fc6591c7c08f9105ee020416d8fd705261f046ab8fc508ce1ab428f42db85b64f8402880b11fee13d42b1443d8df228cc303843c8a1f28bc37c86f124061b147fc8a3326c23e940c482d703f210f619c917685af0b5c27586a907cf4c6423342d78bce1c149fb41898c5e0b5c7fb85270c2217bc2f685d508ce3e446ab81d900ae47942348f53085e069c27087b903110b5651986f10d8a480c37c809126c21b04517871107ce12f486480e705aa1cec3178f4f21ca10f430b8f4903ae07f4890943f214510f607385ef0bda175423390b51aae07648f2904f0066069c0c492110f310b5e28785d326a50b5625e83e70e7228cc37886c524061be4048936121923d5423384f505ae434c3aa846d087a10e428f86b705aa3d6a3aac0e700aa014483d904f0eaa27527adc4670e2211b421c851f01ee4f7216bc05705ae11b401683cf24253d5637c8d57052644427a7c2871aae4b341428f43802e28e6016846c94675064517d3d1270a1b0cb1d93110de217e431a911c943b13043314a198be60894abf481990320a8a50bc181257e05e2507d44d2891282e14182a293d317ccabf49bf810e02249aa4997932e16e42e189be932f265c2de899e8b2315642c849718ab218b24adc093025206ca048d3b10122022c867808d01164a5c4ad49538b721672048d3b101212396046808b01120f1c1e587390e1a179a048c0910f7e1b4c47240918122254c50786931415254e4a9809092cf2864806495b812228a43478a168fab004c01287d492a71a3c34c8a1c91cb02445198699142d1f56196826a812302443ea4817819a032404680892bc1024604880cd004e125404880cd004e205c246481984ba0cea011c0870046004c044813d02ca074240bc7192aad201e1e6903e8fbb0cb437947d58faa1efc3698a388fab0244066966881234c3c04847bf811a022c9f24091ad22022c3df80912672254a048d6912d260242353c0330d4e419442c876e812310343df80912d2201ac06580bf145e1f5419d87dd14461a349d88a128fbb004c012872105064fd43ee47d589ba1efeb4887bf12a6201c5178917010e022c40b88190faa0c5c47283d105c52066046808b01120f841e5870b0d6d1f5648b80870116499412582e127621f5240bc953019602fc043808b06220cec92283d107c2499412582e4900f5a443df80cb0192023404588170e72201c045808907961c34b0789e8902f022c04687bf0196032404483c7100f4a5c20547bfad221efa3e1d3b104d51efeb4e83f114711e5e94386b48d9312ac1f344dd811602241a291868907562c11a439d8f36) (ReplayFast.packedGroup 6 0x33323e9cbbf14d60824621431986d60c6417684bb0fa506160c295fb24915ace03a87650f2b1e540c556b18cb60acc35956af848e1acab56c6350b0d5aae1e882b505c521ee43d83ca8247067c2ca81229f5b022c7d6478d8b4e1e322afc52701de3f842af4c879826318c2298c86a41f03a490787f0ad53030c06b858ead4f0fc41e683c2ad4b04c40e5561396c616e45ab513d89de584a87ed13d0dce43f2b51cd3b1a7a1a3469a56a196162c3cb4fc68d1609584e2f586030bc952163a396130e91492601a80e72491489629a849f24490ba604182e90ef94f06082858ea44b4a0c01c9224871b4f041fb838d29095a6e2f885792d2f1be428f80f708ed5a4e15a894088ef147c23b851aac9b593430956918a8e4f7ab16c71f0c0a1d22203c4072c591f461a492348f6700f43e887b2ad1f117c94c56898da61e02b2ad1510d6158962a384f2abd300ac00c813ca19b004400e80632199563e0ad8642aae31b5c3c0555b80d2135c49b50cd827a05f22ffc0810a6217fa12ac25504be00ba860d18f1eb5079e07382dc828f079c0a34b399672563a85fd0c1217e1b9c86650c18dd61b9486055298e160d24a944a79990a29e48f18c68aa8f2dbc5238209164142ce69290b3156152861238285061a2502a39cacf1c2d51b631691a513dd519e5528b7b197e4e5c698541d998651b45545409a83a2a92608cc111dc9046e08d8fc4a6031a7c68241d9820658920c3c1d9030d47b601c91ec9f6307fc7d8427585ee09d295ec3f12d39047e1e8811ea55703a403a499981f22662567c5eb159d449e89387ea9fcb04147f2471b8b024aaa1cfc39f0e3510f6318843c9437041450d51a98bd65a22832c3952ca9407e80f9300a01f00cc8324c9b8b96326a512c53b144931e61cb900e8037009c00d40af838602ba0dac1b518f128862018a2086e70f4caf4405d80ba0dca893d4012ab541e607492ce9ff3005483c401b8026006a7d5c5f12ae13ea62fa95469f13183ca504f798bde519a564d17d24d6147a48ec6b10d6e152c7d448799f120a8a0a1c0f50285204e2ee891c8f6f014c8d4478d83c25022365c53109ee18844dd881310f112ee3c687b71f564af2256c49d1ef112862b786cb091251ca24cc4ad093212a4250849b1fe112b656484bb096a12b47fc44bba24e12ec7f64ac9959244a27c7c2091f1d59ce386870529d2176c802566d872a55dab34c3d9066a089c21656538e32512414493f4ac77136492d84d6a667173ca0551ef8be60f6499991eeac6f1c7ca6a834508024e2aa71c7190c965124a7194dcac5717ccb3953c3844a4f0ab12c5412061588e2e6940aa4c349849dc535f84b24d7aa41c5f129052b2656491329ff70f5c7fd4e179c2e162c320560bab4257de12383c29473015c51c826aabe7119c236805122e550de03f805b01be50da7f2c5411fc90e461c8919f027246baaf5c0db0c1a1b6480655e187a617bc0cb950aaba30f4c83355cd8c9a4c941ee55b98d6e1ac418486e0ab430c2c142400f847a003a397c35f0e0e1cbaac6c2870de555fe1f89577a90a53a2a70c22d29c155761e69652aaaf44443848888a15342a43425525a2621adaa91c1972aed540e34d869918b5538619a842c868f1c2c1a483472a51434e32691110cd2417c02782d321a5532638e86090dba1d12a42c427084a584c3a352f5805200b4a8492f508d92cd659a8b2b08aa2cb2a31c05524f550fe07a80b2a84313aca1691951ebe1c2ca06c05124f505660ac8380a7cb1c743a453e18a7613ca8f6c4b513b247b47f54785821a1e129eec1d1009a073a9d3c053009e074a965d2cb13b946fe02d82eb237d393e08981a098f3044c0f681a0815f03d402680ae98233044a708c789a571adc172854727c1281e5038e4f274e1a7434b8d2aa74f393c9d38d30a757181c7be53a78cba393cac6537189d64a5a9b5c65b22214d8e30881ff0fd54d7e4e38666a6ab0ad41e882e4a6a7580c39d534f9aae015c94c5345ac4a52ec4e393b72a051c6e2e7871b0e5d4d060a6834526814c463608270a6130cc437c52818d8e4a0297bc3d526114b0e3259522a57f0cf41c8813906c54ad6029804902f90f6e1ed825d25494aae11792c290f721ec1e15295811a019c1869462a4eb02342a2935ea4b315cc8b55245879a109a91bc739084d24760fc891ca4231c143868384a3df0f6497b4ffb86621092564c49909623fea562cac9158911ae97c846b0d61479e2a49120a39717b438a9622a3930ae49db9298a2f716e49ce5177ab4205da507c72710de1f6c507512183fe186288ec2b50d6d444627586b6a1a702b407c9194a19303e405650b583da58d408994c8a1531c2c3818382a0630c3c9b1486581da40c23c7c36b10ca1e3ca064c5183ee57aa50dc3030dde0cea503ca0718a2286c62b50a38dc2151c35b507b810e0f4c83d50858a1a02ca83dc0a72bd141a6272878086cb0cfc1b24bcb8b7a170c5e550558cde2022827c03700de1d943de9346a0630bbc3be4fef89564d127f0c1df26d51e6e0828fee828b3f840a2427586d609d2340c531017a1e6c83446798cf21a0438746778cee57ca806c74520031c0c3584ff58a5a0bec3be46738ce611fa7f7c30323dd3fae073806e828f0dac0a3940c9fcf00e40384fe58dde163a006c36b0ce212ac2d590a9001a)) (q (ReplayFast.packedGroup 6 0x19c03184d7053e15cc13095a68c4f016400083b10c4d02de05b806e8c4f000404c88b90c4e18ac10183a52656244a315c627013222e4000862b074a244a315c06500c60074008834f264e04f44ce85cb02f1189e45c800100ca018c00e80110622517447083a5027a244c09483530fc21e9431388c702f1189e45c8203036606de04796aa80b30ea43b0862b105606dc3b086270dc60074008813d090601643954483819e0304034806500c6120a3b0c6270dc606dc06780c100d20194031801d00221d843bd8059105604f4241c48302f120ae1d2800080b3026400380590b66172c393899d10de21d443b820913f61e7c42587ff0826105c96a862d07ca0f8c29592d08ef71d841d48627000226442ba83a5075201a403189130252231c26b4761875222e403480630c4e226c8c6877a8e5722c4a0088be8c57287ca008a348c4f108c8b4899d00020194031801d00220e941d8813d0c4e05e445c89130252231a211c5cb0845189e3b080990e4e21bc416861d007e04ac31382091122521c2cd939d0496112c33488aa8c4f27ec41591f48abb0f8492145518b864b8c95041b7800206dc44a8923075224cc1d288e9240e2482211c06900c6562a1d4c3b1000106de4918001075206dc2e5806300ca08940bc94cd124106de00081b70846173c0b689331242267449385510f6222522a8c00123c60e944744423836e01940318179024a2484491899d000216d4998883310ea1c9c1d4c3b1126506de491800102e6080c4ce81b712660ea444b41b780d2018c4d385bd10de21d4416884b0aba2482072c265054100060728099084606dc4ce899508ea269c43a884b0aa2189c44f820900025312313c99d132a269c43787db00ca018c3138177024a04dc1a988f88c4f080c0b386272c6a23e2313c99d132a269c43b87ff08ea019c03184170622565ca434551884606dc4ce80e5132a269c43b87ff10ea212c23a809900d2019c032806302fe444c84b8fdd21ba080c2d5862b01d60b74209442381ca09744d640e58846097404c806500c6154407289130e56189c2e596c302fe0494101841300d2018c3fc882d0b4355b42d0462784ba03942a889130c4e09744ce809901ca1544489872b00ca018c8b4944302ee104c4e6812524151cae38a83e12c6a0f3c7a88125026e060c45c89cd0e562674a0f81ac8e57033c00e935281cb03944ce81b78846172c443806300ca05fc38a8423079e01a4031915709ad03962e1861d0aa203940db88fd13f60004313c1372c69000604c806900ce019403191692112430c85c8f9f000248020dbc0e501321544101820900ca018c47e88a3026e05da072c5c300ca018c393886f105a1674092872b0b861c9c437882d0b3a166c020812510ea212c30e8551019e0304032806313f618b448096310ece471c0bb823503460394096810b021a40440db90828aa3026421188eb126e018c0328125133a05dc0be85b30406189c2fc834f025600fc033874907c215443ae462780ce018c3138847109e1f6c3ff84170622565c1a84937824a172cb61490180d201940318f7b0b563f5a475c34f08460974475890128ae2674443c06500c6221a480c25d084623ac1a7806500c627340bf90cd044a58e47744887910e05fa475c5b325f6231e4e685cb2462267240cd05b20da16ac83845c9867e559a211c5c90846049412e941500ca018c878817f0b664bea2e4d0f104060974a0a80990b92001c393881910de23bc416963512be04944a94887844a433240cc72710de1f6c033806306a22404900472b840605da2e4c5c90b8a16fc4ca45c992be16e44ae425da94a4fcca0c4099813224da068c0d30182491a04cc25d01321cac06880c100ce018c40c888684bb1cac12e894f0e66231a12ec099129a0974349894884bb02644a6872b01a203040338063110e0a8c19d962f04ba25142e48699129d17262e488c7a7e604aa04cc0991292019c0348786910f1cac443476180d2018c2d985c309ae15fc4ce40998e56019c03182a105460c4419688c704961d8404c868f128a099447583510fbe1f2416382a712811d8649b80990e5601a403380630d1e0a84151894504961bbc13284d7258e23aa04cc94f0e5602648d5472b874a52744ce8955126e01a4031803f0e56253c26a844b1272170c3b0549d92aa24dcb69894d00c615fcaad495592aa5b4c4a6940112925b54a4e868f12895276b69894d126e1934a4e56d78a9e4652b69d6d32dab0ec44a756d38d2625244aa871d00d2019c34c93f512895b462dc859aad9f0f3c8a456cd8e1a4164b65c2b9079154ae02a952aad934bfc380873aad8f0f04387557f879a0fc4a7b957ead8b0cdc5035577abda55daa70c3ab29c15b0e031806502f90b562b5857d05a92ba68be92f895bb2b7457485b915bd5b068d585d0a1ff1b9437590fea2bf02248af56bf8e6e10b22b1c49d0ac503be07880eea04701fc0429022a17b17642a295d281df03bc85e455f8c42157a222c3d107850e46046844507215af638790598b2a164c0174445888a416230dc7470c355aee1d1842a8acb14b43748564822f045c7a356b98c9207cc32055718c9a55c4adc56b78e92190c0ec8640a10f3d1c7ad86668a33146484356b5a23a151c46e55fb8b0a1bd2621d1451a4a33d42da8cca94d7349c69e8b8923c6) (q (ReplayFast.packedGroup 6 0x19403440d3a1aa30fc61d92430d2630f2034c3f1285e43543a593e526ba50ec9a183cd1f42091c033cc2b0ba23cf477e8e8f1e4638442d5836b17290196a7487050bd62202031c6c3260901663028642807f1154786402180024d7a00fc6d3279500761d7916523ee311a003c105243500060008007075a097400340118862094a003c00100ce0194031801d00220eac150801f04ca01642d9800700020eac03380630542007c1328a3529de088c313401f800e224400083290756019c03182a10022007c1358021000218ac51a40218022000400383ab00ce018c15088910652007c1358715066e034c034806513ea11d421089752782312a003c891000201a4032806300420044003803f01ca1c541d1847502fe2674210882b08da51541d44421800201a403184d709aa569c289842081cb00fc448800100ce018c008801f06520eac13582a0807f001c01f800100ca018c00e8011075601664fa96c3044604f201fc00100ce018c1d180e4800f224401f800709a2267400083a300ce018c19b82a104ca167c09292ed10de20b42d0933100b116864e486991381167e00083a307aa5762003c001007e0e8c00383a9912200040338063066e0a844b98265075104ae1d183d501a308c4213403f807e21842d9806700c623bc8ec82a0807f03442d988910002172c095872b10ea212c1d58001007e088ca77403f800200fc4ce88f30b3d03462d9889100020194031854f112a21ac06885cb0256267401f8861232616840bb40d191220004443833701a12256448800100ce018c008801f07b22254430889706520a847a2826a912f000444880d3066e4f0244ac0011122034c03380630022007c2e58861066e0ca4150936d229a09aa448c00100ce018c1d582a2910f167c430c3ab000120ae2e385c312b9134600083a309a11d862f88a268e5701a403194ab0e4d18ae1d1963502ce53ba313c913135a485445c45a18bf210743a4459f80ca018c00e8011027a05da2a8cf9f1fbe18847ed44d18b9611d2241c093059911d6000806500c608c40bf4423867e5a9a067c3d3287101664d486991341003629a800c800300041cd8001000e016406783b112e9033e0678059000e108c497897a884700041498059019e355c003896b000e1a3c4b6940112f5033e003805912e6033c1d4c69912d5033e02c800712e601a40338693019d04de1258d56819f25b49fa871d12f502662de91f280b3026402c80010762033c09b89a1135a1a644d4413780020e9404c829324a2167a067c001074a0ec412589ad11f2033ca43842308e9033e0348067135226b434989b3134a1c749fa4099819e04dc02c83a9135a026444f8423133a082404c8001003a00441d29445027a0c4424185b3240104de06783a900b226b450c8001074a04aca0089a51aae1a3c4d040cf819e016400083b11359033e02c80cf13521a6434989a12c5e2692067c00120265112060c3df0b41016602c944f01810166268872500b2000409b8a19133a20ac2e1803f02561c9c43a884b019e080c0b993870c5904de00083a5026e092c2a880990182243c095831711860984483868d1302242a09bc24b0aa2030418880590132019403185cb044a05e409b890f0c561d822a8c4d101820c44a4385b30b8616e44ce862b11a91346060831100b200040348063105613441018173044a267409593d112265114125835109ae1f842a7855089a320ac26845a181560b9a268c00100ca018c2688179024a0ec42d044d189a2030418880590002019c01080110b9e172c0b6945d11c250d499b826108de53f2268c05900020ea431389e9133a20ac268462780b2089400080c106220e942cfc92f0255030602c8001013201a403183a90182080c0b9822509ae26742a784170ffa154642591030c59030600083a501820ea402c89e9133a134601f812b019f13440b680d3019e1b0ca02874489a301a4032806302f21354092844b0aa250c448940c180020e9431380590002034c06083b10b3e267409584d11456260450f872b0b1a26442ac868d1422355c1498eca8e575a3c39544d18002189c02c859f09a226741d8963900d2018c4d3886f105a166c22584d3000226744d3886f0fb605cc0b680d30182019c008801f0b1a4cdc8099435049609ac1a89399121e1a4c48544d1933a04ac00083b12c7201a4032806310c2269c4378875105a212c998859b024a112c0bc88b309a121864c08a1f1456034c060806900c6135c26a858d08be1cae3468a108b3f00041d8806500c6172c1128179024a167c2d0c5a11225167e03480630b721c9c437882d2ada167a2d0c3530fc220cc03480630b41189e31388610001189e4e48693138a26044e940598c4e1cac02c88a3013200044488887074a4cac47e48878b6600040328063003a0044101888691230264000806500c600740089201040608244ce85cb110f50f40bc40598e56026431380590b721c9c43b87ff110e2674a4985b90e4e21bc416859b089622d4a7e86990d2622ac9cc88b0910f189c2dc872710de20b403480630b964c8c26a472b80020e94188862700b2019c031872b0b660a7c1259487121e23f434c91cd120e1dee22592988e57004400e813d0622033c060806500c605e411a862b0e551d8618b88c28e57018c03484d50896473446a462b80d2) (ReplayFast.packedGroup 6 0x36c7198efd01ba02040f1810d05f60e7405e4011879e1b0c7a08d5b049a1c2c381865b24f63e341358f110802568473780111d1d093600086c31e8214dc03083cf07a629a49c280d3123250b415c82b707720ecc233826b01b638cc77e8f111cde037404081e3021a0bec0208b35086209348e741d390e217440698a070e3a194c36988dd285a119c2c38f111e6a1d1c1af87cd166a008c53381d314d25224562489b81a6225444bc6c30e961d1438286fb25e1225600f8a069123000482c8f75005d22061b2833f079e065cb2793a725fe542a438c0d30c0a007c41b87d3140d21ae2f5860500d21c1496e9472906f17ac30287090e061784354872a8fa717ac30286c30e96246439583b3259116b606985eb0abf1c549ff431587a64c1a09fc0012261008e06985ef11060f4c0cb890d00d2550c0d18405080630ac7198e1103c2043c825813f0c1a0c5401189be862b000406d80dd00ee5acc6c3413f9f863cf48be85ab1e4501a6000860527225adc395405d827e0d7c1f0805d08261fe43ff87db062a4e3c2dc8c230d26007c610405d81a6080c02e85b3185617ac321405d86be017459d81d3184a4dcc18a405d827e0d7c20083e10e4e21c4034938f0ff64e0c02e841080d329445c992071629017618882030f9a034c02e80690b563cf40b681750ba237ac6c5861d2b8200d41c489990356370a02ec0ed0e4e21b441b87cd00ba3cf479785ad02ea10d42978d8b09c201d43b4881480bb076c2d5805c862b2cec0e9835280d3080c8be8f2302da05d42e88de11afe1874ae08035071226640d58db480bb0f84200876300ba03b43e6813f01a601a42f2886b077e3c8c78e8ea502ea14c417492171afd01a606980690bd617b42e887d30b0e3cb479a83150abe156427b91cd183921ae06985e10b26007c24847cd827e0d7c202840107c2034c3e685b310d64e3c39387ff0fc621bc209882d040622044488eed0ba217acae0944702a2380444a85ab1dbe45f493385930bc122565978a6529a23062448c13f07c24e3c3ff84130822353c06980690e86181477887d30dd23b942cf858691031ec409283530b3a2cb2435c7cd027e034c4bb8c57112221ac4408fb71f861744356872a91033bb46198405080229b44408e010b563b7c8be900d0da64d72440d27f268605746eb8e23034a391a3e6c4050802034c77487cd186622444408eec9123315c6a780d30e8618142cf8c45182a161c2ac8ee48f9b3ba406987cd0c0a30aa3e6cee9080a10040698eed0f9a22062d385a51c023b7c9a1811d22fa17a23e6cc31003e1a4c61741d3acc6309209fc35f00d22efc58d81d311021f34092813e910301a45df835f1636074c3e68d4f00d258845dc8bb30252295c9ed8bb10b0e54bc77247cd80d210045c683e106a61f643f087e510660db413687cd178245942d9859d1765074e1af806916362efc2008b8d07c2074c09283530fb21f941b6826d0f9a0ec45e047cd80d21a4cb2b8bbc83a70d7c0348b1b076204fe09f870d00d22f040698bb5271e1c9c9ca94870f9a21bc125882d176604a42cd8a5708960f4c2f7819703a619a41e492ff011e2eec1538f9d157504fe00080691782034c5da939507c210042028b8d027e100c5d9812914ae55f41e985ef0f6225bcace85d129e249d209fc13f268604749c18ad322850d7e034835f110255045e04881a61e0cfc1e780d311021cfc3a0900d074a13c4443c3610266189a1afc35f0e4a221c38e8890910f0d7c440d53700021c94987833f0e2a034c132825704c6221cb5e435f81a6220438b83a706bd22069878c5710d622043698891aa72281a440c0d30e56220432688878ca6281a440cc4518ae50b460a85870ab217446158f3490d70004202840307c2034c382870311061cfc3a092dd14da23748068c151596136c27783170126036c20887f9103a529c2818c450a9e08bcae048618da609c21afc001079e0cfc1b0835f00a6459438a91a1261e5884099816b0b0e4ac46bb8ee51db658c43b2880113763b8427887b70bbe5b32415c3a526511cae30287448c4f0004ac045a18b3a4694a62459f8bda13ac6a586b48843000412b95650cb25af21d4c2351e99034e2108c3d0752034c61b8069176e24bc3788a2f0622153c61f8c290b7a4e3c8c987ff0bf2535c208442187524fe461f86930d3230ec61c8ae92ca10ea61d493f9187d0ea636183a881a7108438e859f0e7a1cfc069459f88421c0c2cf82b70d65167e2108717187e1c7461d86930002167c4b286270e96182c2d046278002167c2108717187e1c7461d8965080a1a4c2d0c0db187a1614378459f88421c5c61f871d18761a4c61e85710de1108621084d188061b6c3a344218842586c61f4421800225942108c3d0d863e343a28405101a1bc2210c69318761b4cb28917d0f01097632c906280d30fc4034825d0c0a46e461f8421000201a412e86090c160fc4b4e83cd0e0e5a9c15b80db0466546a12ec06904ba1c1c381873d200a11d640986b084bb09748dc8c3f07e210863a38f8d07531b4c61e869318750976034860d075600041f8969d2afe5574a77870726c20adcb5342538bda4f3a072c7131aae4a6439d80570bde17b42ea85d31856174408f8587276a11a47a88f2d1e6a36fcaf484f91bce2cac607812914c501a61f893e501a6)))) (q (q (ReplayFast.packedGroup 6 0x316418b9277054e0b248e287c6859b004462085eb184e3164627839d08621c4494f93cf11164f6c1e78bc3159a29bc59e8317025209441aa87df26b21f2422582cd011e417a1cec011189e31040f18c27003a316460b846708aa354c21880610022305c62085eb023e29bc56680931b6250fc7a585cd0c91078e000801118b231044bf81e30e2619341ce84eb25ba593c35b87050e1a434c15c84652d790e760088c5903c631042f5839c8867577c07b833a83c700040088c410bd625fc62781e309d64b742f287090b26067435b82b72ade57cc8ca41e38022309c6208c1708aa10c40f18f79079a0f441e78a6f17862b3459e831701260944aa444318022540a0c5c1291679034e21983bf1111007621881ff003a004462080d30c9a062c0088c27003a311c62c8c170b0e1564299948d1e6914ce008801d188e316460b80d3184e10c42fc85b31f46211c26fc82d087b1dec2cd40d3886207fc00e80d30e220044620803f0bda13ac21983bf0bce1864af187050a9a5082219c4eb22221ad4329926c886300740088c4105ea106e6238c59184e00fca4680110c9a309c60b855918820e742f78a6f2532112c2cd88311042213428384db01264474566439d8022193462093190876178217ad2dd0e1200c201fc011189e309c6238c59182e161c233803e803b004462082f50c0607fc069871118b2309c20d85b32c3e0e7460b801d2056102c15b8941189e119c22a8430803b0004b0f8011188217ac30e897f04620ebc00e962907d910c60ff902b0816566c78c83010b163afc3748f0c8837004462085eb0e221734b0f839d06be4f3c94f902b076625021cec59f04a640aa1afc011189e309c60b846708aa3c4217ac011188217ac06981e3076a0ecc89e95570b9a385a0f1c011188206a62f5929e821b30d42dc8c2681a70044613801101a657d462d40d38022316c0698c47021a2cf40d485f9184e074e0088c4125f604940948a6f14021ec20d4c011184e00440868b3d18b6310497d81291ef229ba086c01101a6316408681ff0bf200446238c5b18824714a818849189e3e8c3268c17031750b409dc54d0c310436008897f18820434537833f01a6311c62d8c59238a540c4248c4f0c9a00c460b8971041246f45e1410d8bde019a069c01118b6034c1e7871500223104072c5eb0e75034e59e8c270022310497d8125025229bc11287b080cf00041e78197110225bc09d96cc80234fe4008406187a64fea02ec1290b4100fe2ac803e806317b42759111077e1792011c43523b614bc9b7401181a60044326802300621f4c6154031804616cc069886b1855008e008864d01a6008c36180308047008c008864d01a61b4c018d42d2bb9008e02e801101a6008c018806100ce1ce40724061800204340698011004600c477e92791e460184307860d00ba4ec432692f912823d04a1685dd05720adc17d85370b0e38cc06d8f350102078c06e8ff5017a106c3f78e8f07d20da414240678002034c0119279021a017400893b10c9a1c4c39e888b0e76019c0c5911108ca0ae41db96bc83170004069860d0c1e4ec436d80db01ba0f3c1e980311dfa161c79a918f1eb654249da8de71b7e062c2ee86ad1ad638cc7568e6f03521dda0c5c3d324ee3cb41dc84f91c6606a4531406780024ec432687130cce096413396bd29ea13c4ac940318e261d0c97c89410ba6352a011c05d01a6008c0188739285e1d243a58fa1048e247c9ae934300cd00c6008864d01a600c4a16818a8063008c02e80308317034c008944703164ec432695091122015c332418ba7621934333825904ce2242018c6db26ba034ca2380111f1250bc3a481510e0a019c96e87ad050a5424334402386be1f340118030821b174402ec0110c9a034c30285eb0b5a1f4c7bc80310e921c1496e93190bc100c602e8c3314ca30649cb8b2e8023034c4388011021a183c2e88c2b00621ce42f685d50ba6119ca6a8e331e5a3c4493f84331c22043c0f0818b0f3a206c4dd84df1e6a13ec21e8dbe806321c40698c2b0ba2356c008812503a61c7432986d3285a119c788824d05ea00c439d42f581a650b42338f110e8e0d7c9ca8b34849b3094ab98c4c83a721c4069810d185617446ad860f002249e45038f230dc61b0c9c2873b1e8214dc0e98f8d1dfa210c38182fb24fe246435f8e110772091c42f8e3323f23a3a0e9c001002221c4069810d0ba230ac7a08d5b0c1e183420084030b3e0ed41d9927f01b63ba42338e331d5a384406e81691e22020417a81e11fce361a086c8711856004443880d311361ce400f942f140e1b0c3a58745201a1744202870708e2175c79e927f07923c8c70882470b563a3c3388c2e802321c406980110e7217b4233810d0baa174c2e88c2b29aa3cb46f38f110866074c3619515252e3d0493c82470a663c8c74784e1243e19ca086c87118560044a17801f01a617b42338871112a1b0c3a2900d0ba21c0c23885d71bce3c4479e8f4112323c8c7198539048e10c408681e51d1e19cc911818a802321c46158871113617446f38d5b03a61cec445801100631fac1d990ce80231b0c7a093850dc6034c307860d24f23c8c29b8011002e00c412692971d5a24649b885dd05ea1c2c23383cb1c661afc78884012b42043442e84310ea63a3a126c0010a6e018415b83b90766) (q (ReplayFast.packedGroup 6 0x585245ac001280522ce000945291630004a8248ab80024c0a190c0010641228e00095ec913f0004b0b489b800227aa44ac00121152206000919e8d9f0004367487180024d12435c0011ec50dce000837290bf00049e347f580021fd21f6c00107d921760009586868300041a04843800255ba415c0012b7515de000857690370004ab2480d800253d23f7c00129f11fae00093b68fa700049df47cd800248723cec00126c11de600093568eef00044c5475380024172199c00106651afe00092ee8d5f00044064673800248b2301c00122e917f600092888bb7000491740db8002036a2b6c0010ad900be000802e8b5b1b0c15a85ac8bb31b0c46e82b50e161c0c94b918710261d122e4c7152d9d16b612e87448b4318147bc459f867e20aa299c13f11b914162dc91c48903181496e446580025652218c6c30c0a1cac41b92430e0a24641df8ad2871b1c7c1c643f780024e4c2bc860b06664dda1ddc4db2a290ed636194ad03150e3600083f72cd90d9605582e486bf00047bb880d27750bc607b81d084bb4a5c12e891885ab0f5400e42738a9e13fa0c5c0010d861bc44979385201a1ac494487031f190176196892e804716e4616401d80021c7c1c64011802225fc620801d00460174093c0010c9a13ac35b82b9024e581c82c4127800213ac32686b705722224033818b0772119422e968a80bb008c21d8011188201742f78a6f182e008c326801d024e175c93b95cb223a0adc1df8acd073a024c6d682d51aae52cc3d68b97268609ca16ac011188217ac87982cd8ba236fa139cd9306d63682093c0230c9a4c640088c4100ba17bc5378739182e309c011864d003a49dc97c911d0bd21b145668093073a12047a883c5167a0d3409490871b1d0176011843b0046193402e931900461c4c93b83b90e75017600880230c9a310498c85e6807f0f44b64402380020044627801d188225fc613802309d609cc37f87090e1a1adca16911d05722b3482c805d033a00fc940405d8022310427585ed1a96049c02e8f5114de112c59e905f02520944026804f1b9509ce008801d1882008c275951518aa313c96e818900221a3c62d418b800222240ce92dd09d617b495991950afa0b5494082b70d69019e0008889033e4b7427583bf2a4a1ad48ba803f8afa02747af40238022309c627801d1882305c23384550046019c01f87090e1a01742ef95150d6e31541dc868f253e316a02ec0111ea209cc9f78b3d00ba29ba033c011182e115462087390bde29bc0c585d700ce074e15a94bf2239062e0088c410bde29bc39c8f51078e2cf415a805d82522b349ac93a4807f00446138c1708aa354c02e803f14de047c033cacd012636c405a804d009e37741b2818a807f004462083d3032e57442e490ed2d9200fa02ec0111aa631044b785e114de136c008873b11160f3c5668b3d012609442824023800200446138c4f182e11542338c4112fe008c3868c3503a64bfc566805d0e7217ac2f796cd0792311c53782a70b6a554c049835f106236c42e887c9009a469c7ce8b3c80bb004462081d30e12309c60b84551aa601742ec92d680bb1c340088c27182e11546a9805d00ce29ba0e9c7090bbe0efc35b40679e2a00446208c350e1a305c2f292ff09b645f45668f05012616947cd405d802231044bf81972ba243b403392ff007f316c8798b3d29122b32011c011003a310401f80230bd606240e940238022008c5378c27189e305c22a8c4100ba0f441e783b5159a2cf42f3809304a2136c282405d88ce00446138c4f182e11546a9873a807f008c2338011184e313c60b84551aa6310401f87390bd6311c02e84f10bae074c166801705e21c2c35783c885e3354c00e94b305e2433c38c83ba85e3004462a84712b423c143388e82859b00040088a6f182e25fca7a92ff159a02d40498db083a7004487985d106bd01760008f1500220074620897d12fe25e4a8a85e91e12067c0ce83bf0a62549435a8ea100322adc9f380dd1e0a10d42708815103647a44ee85ab0bfa381c3bc8fc506fe0bc4741403f80224bc4620402388ce00446138c4f182e11546a98c410bde5744876896f279e316c8798c470bf207fc0e9868f23ce2cf462a8fd92ac10076000801d002231044bf803f0c9a008c27586b7024e0ae4869846508ba4164017819f1111008e008803f0046311c00e8c59182e161c2ac805d059a047c5378acd0126106e6dd839d816a4ed40278668859b00443268c412632049a02ec0230022106a01fc0110046311c613801d18b23104627803f09d60b342fc812714de0e7438685db078a30d47a883cd0b6a2cf402e8bc2873b004462c8023189e00fc1668c4108620e74329868d18a90e76444871109d61adca1682b72d8e153438c86e0824f0f4c093959c859b004462084eb0bda4b742f287090d6e0ee494f843083c70004b0b8a1b1c85008e000801118b231044bf85eb03c6181c30182cd0e2619349e78bc3073a13ac35b942d2ae24474adc8fad2ade2b343359173232a0c5c05086bd08ba3b1c24680231d850e7600882cd188217ac38993cf1786309c62c8c17073a316c94f806111160f3c5378acd167a024c18b812929a250c43ef844b0f92547c334439d802231040f18c35184e16e460b82cd0bd61c4c9e78bc30c9a0074030811f14de2b3404993190022) (ReplayFast.packedGroup 6 0x141409287a1109206cc3168a651a12153c56540cf943e033a565c95f25ba17b42758a6308ed286640d86571a5d206e565868f0cae01ec6798d23199216f4347889f0cae301c1cd809114322e148c09635139a3f6413e8133238a206c0928aaf0f4221240d694c5030617e468784f115c3257c2f44acd95aa2472565c65714cd2b161e683eb2929230e0498ae0913f01a4048889f11860fcc55dc3370df1230e55d815900d1227e1cb80690cae024419b88c314d1056619b8c79072e10ac44f827f061a056244fc0910df2227c2154abba60a01a255bc65714d3299c62786971a5d299e347869d18a929965548b070126323230bc0c3018e185a531c0c32a39295e36086f087e70fd41f98a358ade160c06d49e98bc21cd438743fd87fa0ffc06d49c58c3207e42f349bf8a36503428f48ef80ae541a3dbc69d1985195e034847d8e420a0c23e440783fe036a034c0690d32101c3478cc5080e01a434c868f19de024452b85b91431101e51a8407034623bc034869d0e4a1edc1cd82830e4226fc04889c516721c5419e89cd0cae27a251aca3511de01a434e87b78f6e004251ac407034623bc03486990d3a28d44e28c30946b01a434c869d11de101c0d189c5240e308a203c9c1080d287ea4d87b094331c9c437882d1431101e20388ef00d21a644e29408880f23bc20380690c8f1a7400844078122191c203846491df01a4347869911de347c6778a1f1556024451a8a57ab3e59f44e6833d0736342c8c096350266108438f8d3894a32b542694a35a3c6331250fcfd92b3e16f434c868f0e4e21bc4168a1f198923be034869d11de0042515c34507d64e2ca2f48ef8e4202441419563073601ec4df82a11036095439280690d32310c4774a1f8b7a28662cd865f290d23beb2c958485ab01ec1cd8091137e0a84483802f256e1352034c8ef05aa286438f8725143e281c2e580691a09289e32c86b0943f596450ccd3311df0b5434988ef1a5e1c7c3928a070b9601a468149798b9626042b6897880d317ac0344a1187d649124e9c5eb0c92190c303856c91df270447747b78e420a0c1ca89bf04620244ab189d30b9601ec38486fd05421edc0c048ef8d3e004447782d5138b558c141872101220e6c2e5807b14160a844df881b04aa3d1c0c0915d06020c0c85449bf86925832477c2d50e4a17cc4778a07137e28444e28d04942323bc34982d5137e1c9450385f31a06271638f85cb00d126fe47789c51a6523beb2c8d332cb223ba232c5f30b9611944c0856c91df270434f82d50022191e1cd822505061c8404895630b9601ec0c0817f14160a8409a8131029a20ac32b802f244257bc3428241061e1224431928d01b6548c32346df8ca623ba16ac9bf05aa0f4c36f94d51a651b7e0cb8d048dbb1b7c36e80da93a70e5c03d89d29403505c4d349bf85aa26fc1f58693138228024dfc39b05aa26fc3498a01080234ba500c0cf1a0526fe34f80111ece10041418721068a0e1c0a583ff07fa0b54048956300f6282c15082550676031c30c8f791a110b5616a89bf1a3127061f583951ecd26fe3498d1707363d9c2008d1c85ab26fc04889c1071e4604131825714020b546994a01954a2ff410483cf0e2a0d1465f89fb0bf234cc9b3871f29a658dc3558964938326fc4e049eb8b7a33a24e3c71f084258da4dfc9bf0d262a8cb2c8aa8937f1a4c04889bf071e0f6c4f589c705aa34ba4e3cb0317f6082418b8e471d6e25d48ae49bf8d2626fc1cd8f670802271c66149eba302098c1ed83cf0e2a0d14048872105060e1c7fc86270cae4adcaf749e9abde4adcb0249d381221c841418a0b0d0a0c9419a86d513a60fd406d49dd82524d424e9c09105460e0419a814d01b509f613e82570541273613192be93931a7c00849c7a3c62dfa4e2c6931a5d26fe4df8cbc93832a9465f91e316f526fe5bc91e3154526ee1e8963c936713c488e4939875624e24d6c7e506d926a63609304934b08c49fe40238046307a4d0c579133b17c4324499989e21ac249cc22b202e24e4b1549958daa1b5c06d49918daa4f8c2a187809317024c6cc44758d863e3492187070e0611d41e249818c16143a4bed3cd26c659321fbc60907ed25ee1f091ba92f32d6406d495592aa1d124bbc31f0656036a4bac0c522c125260c7832089f310744a744f7929225d427c84f7208125d688584fd20892526823911909f64432315c60b0e91108e3a491710e8d0d962759688836b0f7c1b2401d8c560fc4b4e83cd067e00742118f510746462c9a1955d29de58d495a824105fa086c1168133036a00bc278894891ab0cd446a40658c0a0192232c5f308c921769e6860b10b925ce07b80b2800300047d6496d8002457a4b5c0012aed259600096bc92bf000482c495d800255fa4aac0012d6d0e4600083908f6f00043db494f8002521212ac00104a92476000891c929b0004a944949800257aa4a2c0012335076600081d8927300048f74937800248a2499c0012a49249e00091c8868f00041a34923800249d2490c00125e9195e000865692270004940490f800241ea485c00123b9241e0008fae920300046b5479b80021e6a47ec001206123e6000968c91e70004a6f48ef8002571a475c0012d1523a600089c691c30004b3348d5800248aa463c0011ead230e000963e917f000481448b98002))) (q (ReplayFast.packedGroup 6 0x379e15195a108490846073821095af2b5c7c04ddd9bba12f42578fd48933161c24c49f58b56445a397c3d507464e8cb0f85cd0e5e0a544fa4de1820616320b1c163270137767ed84b722192f6e5ed85b91799372e200962c9b8717149cb4db58afe4bca6d8c4791e4501662f580589b5b113c0084da18116021c17247d58116021c3ea82e299432b9c2dc8af0989f192c6274c5f8e8217a262ecc5d18bd308e65085bf1845008e4aa802282830f940a0836e9b2724dc37a40bf817e032c19d4d8b889e166a6bfc2ff05092cbe51a86f8910f0cfc443456591ca2cba0ccc34d033103c607885649243009449043bd8e0e0ef26b5c57922d50c562f7831483a70f440e94a1f8c9e287a1bec0812045046e1be811a9a5734ac3594d53876205ea435d69d10d5352e07491be9a3f043c7a448f9810e23e2510c0d51441000e2558002990f00dc96049278116249a490c017124131e60768fba841f03b410748eb91ca23aa53ec2f91f9522d69d888b4916353dc4584a7b94fa170c53d431fa322334a14dc281063e0a6a635c4490e0a1a221dec70d077a2b4a62dc6bf039d043608685bf0b8a32923bbc40508061dda440c405207a4f921a0c3a50682220262cd0ff21f9313662b85f518992f7e4b88b4092a72f7c4a98bd098af0f641d5822322ed315632a848708b2164c8ea4c4f8e3a2592626c22307b257e4a7080b0910322040148626988b34cc3478d38987b08c409583a300f630d261dc197264130e616c933c986f2ff43478c02986b05fc60f8fc4910f0e941e7888693eb0e94118812b1e9a07ec4fa413984c604e497b4c2d985a1a4cb224c3384ce4b0a618c3f127c930b6555868f15492d2e5a58c2d16992d2e2e18b4a985f04a44a94c2d8b8651fa614c2312a25308653f8953151127ae610868f13d63462613ccbf0b7233a2610ccef0b7a347a60fc181022205fa60cc069173a1a645cd4c0fa28a1a645da4bdd8bfa1d125e0c95319b52efeab58b6e962b2c542e194ae977b135c26c848708dd2eee0ce8ae0977306745db85e50e1a40f25dbc19d0bcd2cb62ba8b2c976b4faca4b4bb19992170c6914b97a9322d42091c34d02452e5603d83ab17270cdc15282a30f5a0c343794b598c0e24da597c3d3101a559a596c459090e134a595c22f01b5195e7a58656956f2adc16f4acd889e321a537cc210d26308a1dec605077a1d22364c4a71fc506ee36481ba8f83570ca128fda833306643e04a198e2645224bcc5c5002125562df85c5193911f6081896c86931a7434f8d3282b3059c0b6842680d3056403480911aae4a64a5d864d0e261c7c23e83490e1e0e6c0a594e688fb1c4c23e494d818e0cea474c94124ee1b642794849809e014c0ea482b90be075216ac9790c1225520acc82b02b21a4c0348d5704ca0b545c2415980d2355c132815917120b5647488490d2601a416a8cc891d3212434f869300d202446ab92992976092c225882b002233cc6878871129a052c2dc812321ea04c4557484982b233340ac88490b7233da424c84902b223a434b8c590736172c77448e99056056469c484980d2355c1258159228a521a415c06905ab4a646ab82672976193438980910e420a0c4c893f5213a10dc41582d52c0912864af85e088fb0d14483438784ce09640174363818a03642c6415980d205641b1857f24064944048834710360ce44388721289212841418293070e036a1b1c0692b56024450c83630df21bc419c828705261b1448983fd16550d8e392806907ba05644248a1906c602442c2857111d21bcc94c891321820ff41cd814d07020a2c23e48e98ae201a4133836301220a1c14a8293126e23a433190c1029a11f2474c70b0e0623a41c3c14f070d2126a5d809128fa4a3cb4d96070672151c5378d5712260a4c0a783fd2bf911f610e8176881316142b892a284ff01ec1cd82a482b305640348409012221c403d839b029604c413f8177042a088451a83f392261bc20acc40900f611f4034864d02b20fcc2d9963b01ae2b321f9c0692532112c50c824b10921c9c437882d0b362cba0acc0690122102443887130c9a4a6450c884902b20e6c03d827f029615bc51a8b2d0996049408995b102fe40840f88b5907e52e362e18c6a96b32c54a2b92fd19c90fce125891f267505660488337260a1be41f98158959b0244b1d84d7018e2b3259cc6c527bd2cd67e386f0965f521c5ab4b2d8b061334265818102fa25d491c4b2b829a0e0258ad55f19752ba65e58bdd0b722f3a44ad1cd16c50d8e1c7833d04ca454c33283630c9e5872204c06910921c941cd840918563ba2424c091067a2252204c5b30e4a01a420483dd21a22ba434b884895d333249cb8aae959754f48d94ab7a8b60b8a537c09114cb00bc4748a1f88ba198a50ccd5700d12736b20930903b23fea2b5c57d0ad6036a204c06924c21024034489f818e035c11a484994de4e5c613462b83b205e2204d3b90c961174b0240cf8e3e10243154069819e3e440344657a76a579426c40cf80d2033c55b8657103715fc2e591a325e6496c2a586f08a0b1a5c00840cf80d23e4406743dba3be4adc269427d865a1ea2067c81b1a3a206c9f4889f1802330c13e872725f621dc09287ff019e342213ec81b14321a5c627807b19da227c600839b01222aa4104920716fe58d41ed89cd04fa) (q (ReplayFast.packedGroup 6 0x167c19f801d0e2a195479684d509ae10e47cf868714360a8a21fc6970d3a32f21b1c3630ac6459c19f8715261e221c95b8441087e110c33a87228ac701e41b1833f0e2a4c3c44392b7088210fcb1a95390b3e00740b585630cf20a8ca8a84670056004409c93210236580c2f096ad1bb9158e2e6872286c754e403c93350022119c1b184a7096644221b1d635024a11fc2f5836288ff1c5439d436388fe158a03cd30f110e00b4b1a9539067e1c5403c83632356502ca5287050e061c640b584672c160a8c19c873b0bee16242788e8286c74c3c443833f0e2a0d8c33e87318882379a33ec07906c601ec9878887005a0cfc38a867d2c161c8c15193d723be134c3778a268cfb01e48c086c12b1a1a1a23fcd1507b74b8c5e0436380f24c3c443833f0e2a0d8c23f83da8ac71edc66743dbaa72119cb1a856302d619f40088c2b07b519f603c8363261e221c0159181067e0d9c00e87152a7a046c39184208ac754e423385298ba2107c008447f8e464ada1b1d181261e221c00e85d10d820d8c21f951486c71a1ca38828b159654f47a64079a61e221cb1a953900f20d8ca52847f088611c424980c701ae247223fd4a50b0e28240b5858708ce0044a6083db8ac644ac251912886c74c3c443802d067e01e4b05859f003a0f6c1b1858700f60a8c082833a87b74c3c443833f00f254e438a8a0700f61c8c1ed4079aa7258d49878887067e1c5403c94a50e321cc42338587256e05ac7524079a61e221c32a802d0b3e0cfc1b3801d0e2a1e047cd859308fe41cc2788bbb0d62286c03c447fa61e221c01683670caa3e6c7038781090e01ec24b9539003a167cb1a81252302092c217833f177a134c2d9816702ae112c21c852908fe57c433e88150b4620c442892c50cc234d240accbb199a2a145ec8209217d11fe3358139050e558434383c306120cec06e8a6308fd14a629485a3106221443308baa8a5330645cf447f9d42424c29484e1102a47a43b4847f00ea2b5a7cfc67d0d613e6e3c0930f110e121c03d801d2c6a0494015833f0236030c06b8f1d0b1a16cc269844b19624b1468a4781a61e221c32a953923020cfc38a84670b0e17446158f9b0b2600443c0828b1f3e45f433ac6750d613e7e32a84f118d53e6e38a85f70e753e2625780109e3b31140f88c34890b10fc24295b8987b30f478e8cc09f031b04a344f7b99c2332a1b3c26306cd3dd644f81032c7535fe1528d7f05413c762278453191530f6228845318cd284603b95bc93ff17aca23494d93fe5a8a397c13f0d8256d21eac8510cc10e8606c894c82730354061833a82370684990401d803a046a095c46f24a5046e09c812b07d604e408d85cb187904e61ea83a1261e4604b1a872f02720fac50881531ecd315685a937502fd1cbe19b872f0df1056666685c31a4d04e608d8159265a4c3c4438659005a04e403d83a11e3a381c2788723090e315426b907317763d3435888b30d6d3c760ac932d2a72385e78e8d14988b0cfc1e29343216a05fa4ffce17188905661d0963507aa059c216811b0b9e54e41d0963523024c3c4438659005a04e41ea8335050e05641f783ed090a27fc3918e071df927fe4ca8686932f265c4d889ff0b6a27427b3c425050e0e027b1c2952c753d5e2c186f89e93196475f917f0dc13d1627486b69e7b01a468a46778a8a1ad203cc677132a01e41514f2faa02178a796c48723be545a78ecd130d32342278cc45519953c463498d029dfb344c687868d1a11385e34986991a5d379e24384432b69312e582869b161d282e27492769413119c75244b98f0212fc25984b91fe1107ea2a841f28a1273623893e725f125fe015846c910b088c2164781910a12bc25b90028ec3152c3a2472f8de610b40ec84248a272734a084163a2fa4d7497c411b874246040b1811a86830234274834086c30d843378671222d0d8686c866d21c1046e1d0811b230106ee3fa86b682370e841ea871504ae06ec39d8a09066e5994a70821b1dfa046c98295bd125e1be41b0816726ba244c2898c2b28aa25fa0ddc25702720e841ea81bb05460d843978e17261e08b410d834100561d8443c8247061a3afa3b0c99505021e0427680da8e5f0f541d0825706c209945058a0686c30e647b08de68377099409c83d506c206ec397823104364c3c1a08011066a312c503472f874206ec1ea8427142230d20ddc26506c20c94143833502720f542e887610256119c98783410022281c39781bb09160fb2397c58b21ce218c2a0868686c30cd4132813907420f547b093f92356459c98787050e0e1c0c1a0836102b21cbc7888f1908ce503c6204f1988924d743584f1581d601d2397c72f07aa04e498783411e2a0e847b08ddd2b221f0278ac5871fca1ed2788c4ed07d93c2689f8c951996461469245898de216243584efd8d8254542c486f49dbf428c3594ebf8d661ad4046813e9d4b06ec0084885a25612f47f943a38e7e1c8a1a1c05508d9058e1d183d502c658d208dc3a307aa0d8438388850236086c11885d10685046e1d183d50236109a4e6d01d139916262858588868746bc1a14ea1a20e42641b590de9d074d742244343868605f2721cc35084d385e1d183d527465aec2e88c349c0f1c54987833f12c9312e192828701b6122c3438fe51895046e1b0811b02ed37ae01a80331b1d) (ReplayFast.packedGroup 6 0xcfc987871512a6221a00ec26307260072131c01d074e4fcc39841ad908645ca00ec3a9035a3e4400e85c9079e4a941318257261e221c3da86c5067a2bf44af861925b90cf60d683a91f220cf21d4c3cf0e2a1cc40d6801d076a1cea1d2c2b512390e8e0508520835b00741e78715234206b4a9c8d0d1a221a34683433d835a3452132c6c3270a15ac6c94167a5721d2a00ec33f2a660072099c7c1002101e642f95f8803b11fc1d2801d00f22bf48c0826304ca095cb1a833f261e1c540b38887026613c421089990d8a244c49b8f5708ce124c2214167874a007403c92cd003a0e948c08265035a5a8a00ec3a527e611fc1d2918104c6095c98789ff003a3e44531401d88fe0e948c0826304ae4c3c4ff895f04ca0cfcb1a83cf035a1c54343888702661964278833d08420e8c153801d077e317a00ec01d035a0e94b1a833f26524604125826528f2059c03d847f0eaa3d347ba83a882cf30840928167131631145d543a387920e8c1e14c45a2821f1c4178c370d1a31524c5cab1192a262c587447f874a11fc63583a527e611fe0d68d150abe17dc65e83a5067e58d41e7891d261e58dc443807b0b963c7432c8c4524fe3d34276847f0fa532f60d68d150abe17dc1d29181067e58d41e7891d056e09949878715110e19642768a070d861bc48aa85850e96101406d4c6ba59a01e261ecca3198e11e4612424d987a093262accf1198e3244aa98d20986f33ac66093311a35308e78c8c9485ab172c16a4c2198122ffc3468c04983733c466385b51a411a1e2338011185617442c38686941305c45044c1991d210e493b4bfd95ca319c0498a8287470efc1d186b897f74f843784bdb8e0624624c5d0b313152f06a3c89730eb602cc05a829f018a005c1424bbd83e21d225d5d69f1615167e35986b50cb213ca0d6c59f03592e863078f7c89db13b436c86b0835b54e40d64b9d8aea209419c84769733244c35941ad80d206b257ec3ff0ea92bee0cd92348f2b1e5411d4933805e13c449949999d7e022c09f8999005d17f6361938509033e343a286f10bfa24ba0d6c3a52302120439886c3074a1c9438a82630de20f3cb1a81ad026645542b885851d7e1d2c2028778959b15e42e845bf8b7e336a565d3b31845271e2dc8cda90ff1534adc433da3020f3c987833d0e2a271a240c06909011e56384960e89030cfca998731261e0e948c08afb04ae2b2c13189ff090251e400e85b3079e58d46d58bdb159a306c03d8d771e3a3154934927f1c461d94700887f021e1e5257dc731074a2b2c987833f0e2a221c4a987251dd22b5e2e58a06959b2e642dc8ba095971c940d64a81986e1a643498bfa89031c9438a83cf229206b2018c605106e120401890da93ff18142f589ff112121b634c886c835b06b41d28a638e620f3c23a8405261e100c36191810de228d42b5833f003a54cc36186f11596174433a8f4c94770a4c49741ad867e54cc0d649538cb21c7436992b70d0521b63478d0a835b1cc419f930f074a0f3c43683e1078a58d40898627003a0cfcb1a81252302092c1e783e107860a9c1e28183035a310c4a981250e4e21bc4168ee90b3a059c65b8a810412391a4a9cc4312a506b651d8699176a27dc3cf87c5105a450461081ad15f928ee34c8acc90db0e945319635024a28ec34c91450e4e21bc4368877105a1f943ff841106223ba42ce95f123762e7251dcbb5147634648eb8aa494772ed48fa938f0ffe104418b8afd041228ea531c01d261e1cc44438acd0d321a745318c36959b2ff4349869f17f6298e00884872ca1254e393886f105a16744a9869917a9289e1449656923b0f2440a8e4e8b1304142c448678786102c40ac3c303ee0f223e4c0d905091ede29e931c8f03041495c952106751cce31a863f0402210a398c3a500f11cbe25c80108d0f3c2461e912a8cfb4d7483086f08cf7244c6c946798b6e2a0a33ac2951421195600b8d7e887f30f421f8697159901e61e7807887b7196c1ed4589abbe0cea2b1d5bf1e990f6e09f83db01163afa03cc33f207601e228ec1970bde164c27885e688930364a0d44438e0a1c0c2244441818a031c37043db827e1aac0658f4886cf5794b0043418caa31aa08dc303067501e638a807922924c3c44380790f6a0f6c19f854b05ae4c3c44383db08820d0403c964b003a167c1a08079261e221c1ed871506ce0cfc01592b70cf6152c221844102360354370940b0e5d110e19f8715256e10dcb1a844310ce14743da84c70cf64d7223fc077045e05fa1edc3db00f217c423f43db868201e49878887005a4604a9c833f06ce0074221903d17760f6c3da8f1d00f60a2ca05865900560cfc98787150ac61c143978e168ac71a246208d150d2e343a221c02b067e046c2f685930bc218642a687b487b758d40b585b3068201e4092918104964c3c443802d0b3e0cfc1b380d5207a2eec32c86b7054e0f6c3828449089611642e8871910f20c4465885a310621f241638afa87b74c3c443859f00f20d041b3802d067e40f45dd963510ce16cc09295390e2a477c28e96c1294a15d468a83db199a1a646614363856e3d121a0c07906ce0d0203cd30f110e0cfc38a807906c61ccc3988367230201e41b1873308861c8c2e5807b261e221c015833f003a1c542108f1d0235110e8c0807906c6172c03d930f110e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a40598d5706161c6c521824919f62a4c68482090b7a269c8eb809910ea0f842fc884b248625c468242498492290c6ab80b30e360c2c3a69207176a330c659938f0e4e08243ff887510960e3c4b88aa48e9b355c059830b148609249f68a5315524e3c3b18a9b134e21d4425886f105a4fb44578a7f232200445248aa5185a3e8c38e96570da617e44bd874c949324bca8c89370b23183c20292428493355c12480b30e360c2c2c84a439aae02cc1858cdd15122d6c8f18c9c8e3709246ab80b3061629645908bf123c62f42185c0b31aae290c5248a6b240e29cc6618ca901221c942f58605003e281c2e5871b13021904210856d0e960c2c180943494e7290c5248d57016629ac9038091198610c4361912728d2004434b8d0294d7355c0598ced14d633a43498ce7003e18146694a6b8862334a524cd5701662dfc524967b003e18145b24a4988622d92521c0b31aae2aa45218c2d003e18145494a43955222bc42e86c3154651a4282459196de551c5df8a430b222dea521cb6f169e551c5df89fb23ea17e41f0924316fd195e23c9128816701a4546801d0166195c34c8c81168a29d48f18c648caf2a34059801d0492355c34e80110d320e4452187250cae2924a208a6b1ef621845714a49985a2acc4308a3e8caf522432b8a8694871a6454e9441196d195ea4485b30576195c6ce43918d32567c5b98a4b164a08245c48b5f0b7a02648fa82738bf20f849f240b384922a34059801d01221a3c139827d14f2449c4978c7f14e60c441048c6f240109f65a19127169109ce5e49127178902ce34e868f01220924546889500220e4413986c1224e5564059827d147b2bc4521920715cd02ce15d947701661f8c6ce88771542269c54842738d1e09cc52486c3125e1bc4188832d0a9e28f457f8f8f0b7a2baa524c27d161909ce34e80110d1e0aeca3b948917821f7c2d98e071b3a20840c58273152a01ec22584f124a509ce361818b0de2136c139439184920e448938be717f216f413e948915850e466038a5b14921b0c15d83911b392926603805d157d2256347809116121a3c048801d112a1b0c893892f0de22e5c5248b710622153c7c7489596ae115444a4b09803a2ca48938b22951b2c2400e8a8d0d322d1434c8c1394ea31949038c70951b304c00e883d8d32305c41e8ccd0da61c743958cac907b510455986d3279659442fc8a8d08e616e441e4c1796a611548e68b5e9827355c3928c89003a355c39286992cf630b4a208f7a96130244347869d16122cdc7c09127182d2cde649834918252c2634e8b091f020042584c69d0d1e230c13e8bc1002251a43618e00918700745c28b3706931b0ca34430781aa0c1c5cc4249989a36d462683ab1c9e0eac6ab8c4d0e4a230c1a48a0700f635fc1508249048e5a9a1a4c3ab16120d246ab8337275a597c00848c38e4a355c6ee8b0907560074614967b191230b45e093951b5604a44614b09989a36d45844c8f87562572584cddd189a007403486990d1e2f040318b091702323c6ce8aaa9c9f1c7c4ae4ddd87563772721c68f0d3259eca448b089c2f1834277900c9c0f1a3c700caaf161a36761288d9c9bcf00745c489a9170931361a48d57189a50746c94ddd87ae0ca4a254d93803a2dfa626c34918520eac62686990d3a004403d82a50652056434c9582989b30a400e8699171130a61a483ab066e4eb46c995bc869301a46268d570e4a30a46da8bab069200425d5c231075601ec2e58baa98530eac6148a068b1701ec2c54db587e24eba614c01d046201ec2e58c289b2701dc19a82a48b1703fc2c54c299852307c32a813c98b70cd419292bd01b531366ab8337125e494498286c114d1049e9d881269777172c6da4021802e008225dc36b097513b632c84ec86c719641b148918cb23d1242ac3ab189920ae42a86608bff17cc62d42f5a9e620aa0f2c1e50bfd03260648bba81a733c4448406780ce034c17a4021804a008225dc2f7097532fe074904e91f303dc47c411f856a047c7d04aa5954a478c65f4949856a074cb4c89bb0a8e25226bbc2b511ba145c4ca8ede9a5711440084cf1811202342f24cbd87b24fea250c7f509410de61bc82a498df31bc2de8c7e9673193435b8b3912813216af48f5b24a531ae35890bd0e99317e09e818086cf05ac1b34c5588c6116c1b94c4787a60392622d4c90da61c74b44872b27bd30e6361894098430f341f8847497b708cc4894bab9c86158c39c864295fb311c2ab8c8494c7086c11685c893ff0fc41e6864d29de3da4214498b89d644724a9c3d1056a34aa48ec60b043a191242dc85b24d1241eb42805126a9221e0fc80da9027087411789128eab13aca1695b90882150423b47318bd6178a397cc6701262b92343c0c32a6915de2bb84d68c4f1b4c4a045c9a76210822d6c41f255e1cba2aec81321d511fe27280da86bf1d043a1835e88870ad45ed85ac88431b6c36c80da879f013c61c43b58ada19221a0c34119050ea69e48cc0874f2bbc0498c728727346c553820917fd0e464b98f4b0de90e3ea6282090bf2157420943418b6a31ca19fc5eb0c0a57040b9864084c72a7c54185b5151d095e2b993e0803b1c5400e930f079e0cfc131838f0e420a0ca4891af254a044412b89070c4e0e4495b834084c7098c398433d997211546414263803a) (ReplayFast.packedGroup 6 0xb3a285c50b0e7529ceaf393ee92ff00544bf4a7181b648e40f892108dc315043704a6b8bde3cba533c029002a09aa532cc730b6e3052530c5412b712976225824b0cd1296ea5d960714c929462c39132949315ac29149b395522dfc0948cc28feb1fd428f43a58cb226cc1d24a3f998e04a4556499d95ca04a45204569818e13942b48476931f2e1c3468b8292730d14972490d809e432243fd17d15921482429c8530cc121b634d80108def2dd483f8b548cf7325c22a8cce8acf34acaa84511868a100497244e9971a317222cc05304d51026045808705c50c1e2c283070811009e009802708da5842110c6c326ee3e343a281ff0ad506562f8960f2352036a098c5f3044a48ca055c015032a04c4a85400780ca08840558007065a5aaa110c007044215d4323429b820225b20e3c2190452071a110c00700ca0a6c10a822108b1071e0e3939f011a139433d445981220fca14dc647000e2214032807b0ace4bcc8d1809107a6116414d871b0bea13a4360951509121bdc2888937031e0742274d2032c76035c27445678ace0f4c0324567910a001c38d920300ca0a6c03d85f501221a3c43f890d10da02442b3487f853601ec43f86530d82545437b84e5126e063c2fa81cf026225ea43fc29b0e36197443f84eb1a1d21fe00e813b054235fc123865b0d6d21b68678b2d077e0dca2b3c29b08c211640c784e988160dca230ca511ee50ace2fa80a724e50a6e2fa80a7247904ee135824124b904d62b9899c800f191c0038065044a3eaa060c87f0d61001e32e8c0f00ca04ec05582bb0d3a00440d1807b000e13ac82f95b7099604d2003c065003a1a74008807b027602ac1ef82bb0d3202440d1886d0e4e21bc3ed80c1289a001c51f813590d2453a060cb53131e2dca003c07b015606d4060829b2ad20acc09a95b72b5e159c003845908c224e209ac0ab07be1394274885f12ee04d449cc18d005d1d36274802e827719746078065003a24e43a6813a9273019400e865d1c861a6449c8d12948754ac23648f7a3f6403a09dc3d311ee1c2409d4a3f82e605b499b49ad8bea0f4ca3288f692730f4c2fa92850ca61c74369965713220a0442f8135147a25ea442c01d1109034e2f7911b01a52216032869d110a24e42e58010910b0194442806515a21a648a2869900ca024451f958507560f643c894e1135a228a51fc65d1c8526b63298c310e821d0c4d64a3d832604c40e74a0189ca15047b94485890e12124d6c5490d0526962a4854b0e9525264a496aa90d336144348dbc92f71ed435982b9005d23e64ca847e826b04d4aaa48f789d6567223fc6b30d620adc23f413b8bea13aca16964f177204ea457c6211dc5221619487e587b20eac4424751884226ea1b9c75106e51f6662d89a480cb007445786990d1e019447b88f90fb2218468547d9935a25ec03288af11ee23e434c886d2cae09b43ec8a3f15da481c57147d9a8ee1f643f289eb87220db24d6c065115e23dc47c869916d125ee03288af11ee23e434c8ba491f30244018827d0e9923de457869917122acc666920719ed22be34e8065115e230e38d8010915f019445786c10ca64c44867942d054e191c2ba86f706222db4ad18a3c915f1a3c048806514ce343c2ba85ed09d609f4b4b47838f0611da44ac34d04a920561e882b526aa02a40518891010e203445888150eee108427286b490cf0f4415a87a926aa224404380a9101a22c422488f8907b0ad44334067a70a1b0ca1687090e06019c7c64751857222c23a6c65d0d3a004438d869909d64514b448e428e371b0ca4046bd87e242021c8c3e1275d0c2e1e685f10e761bec38083f1200a5a9ca7694e90e8e07e43a886ad108608cc0d6851b0d7a10a213ec4eb223a074c384806684930ad497296b526920fb2032c65d00c9056615a82710dae219a032c01d00c902ce10f8bda80cb026412580650166056434c9487049209f464042498132019405981590d1e092404c824b18de521a13ec5bd18e10566059806501321a64609869d0d1e1c6c59b40b380ca23dc34c868f04fa2d12032c0650166056404c824b0d321c94a438c430493092ca438091224e2c520acc09904961a64a4389eb0132092c34794870b661a7400883510fbe2144330844b176224bc0c58ad5052a1352059c0650d3a02cc41e86990d1e2aaca208ce08167026438d80990496521c2d9801124a251a4362857f1ec50196032840d016622541c840b38d3a1a3c059883d2b3d02ce04c871b1185019634e868f0d320264125874d00ca02cc008815904922fd4a4385bd17c50926048912717e628045f0415986922e3c54083512cae09249d740b38166092c3928f85290d02ce3478c070d321c6c60540658e9a1a64059806502b109263ec826d07c226b20acc0630132092ca43824913d5019605980630d1e1a646da80651a1502ce3a6868f0d32026412580b306160564a43430b93522ec4a4340b38d3202cc34e874d06165104666430b861600423a6c69d0d1e1a643a68b2516462c6c7c088948e9b02643a680630492567a3a6c68f0d32379a38dd39b1f0254543608287296d0c2e19b92508167024434c868f0166298452e912714b502ce04c80b300c630b4124c71d144e2572059caaf13522aca04cc01d0132355c0598b410132355c0598a7118da481c6304099803a)) (q (ReplayFast.packedGroup 6 0x17bc0cb803e8dcb5734aea46a99a761aa469686af8e261aba354c6a90d5f018468646a9803a1b0c37e891911ba0124acc8d4687ab0d3c1988c0516165664aa543318d520f5435796410dca0f543578331056a1b1c43546e58d5e4c241ea46af8d5e1aa41ea83d7023e34ea357c6a907aa0f5c35782ad078e065c68646af8d520f54357818f056a5a62357c6a907aa1abc97282b50e163b7a357c6a907aa288c47980c70ea11aa61f88d3a8cc3067c49943d58c5a331c1ea8aad0cc2306c4ee834f2b3204dc696466187aa288c3308c91061634ea330c01d0d5234b4acc8b8307aa13d451f8c49278a1982354cd0d0e2617ac9e743d587aa34b43898cbd1a190f56585801d170619a4acc8c4928ee0f543ef4675826e0d42334c9ad1a1918b600e8b828c2f447c4fa909a8427039c10945ad861a091c76f45638526459a2b0ca5502522e7a203c53f080d13ce1ba82468883263c5be442b81064a421f5d02f005a3f221ccc6e50ac106e61e683eb072a03441e6839507d6109c111806907d60e542d6842b2ce249040dc943f079a0d14403838d0732158a0dcc1b9072a0f341a28807071a27045629339056e59c422086b10e0613cc51586731ebe03d423b44418dc2110423b45ad872a185c7769671073201a419a83cd068a201c1c681b9072a4ce415b945f207a176c30885d508ee16b230bc069068a17e40dc8395079a201c1c689c1158a59c41cc8d150b5a17b427987548b5b25cc2b14591933a2ae22b1cdab156a2c4c0498c9689e71c2438185e1145506e699c83cd068a201c3568395056e517c1f58427084a07b444d833511aa248c27781b926ea3d9c2b141b9879a0e541f5842728be0da40dc93cf1dde3bac7718ed50dca13ca2b1c3eb079a0e54213945f084a0d1440381ed11aa13bc272838d0732313468a44f385f614e43f993d8899b012433241ad9ebe06b430b43dda5f245646b243cf87b21c4c8a54249845653fa0acc64d23321c4c1e8827d056a237488e8a0b11622034b4092ff0492145c0ac91470dbd0f2e3268fb3056a19a44a99111120d0d1e7d9811e8683144441e429b9f16450211fd2f90c9a1bc494c850926310806996953102e22e4a0a6c4010e8d01e6046814d088e01e427980c701ae0fca0a7c10b201501e611f82010bae053c03c8959088e0234a238386847f053433286a90de1080632686650c9a111c046829b0e72080411f426394f6098a14dc4470cc6015c3f7426f956a521c527423f8bc616541c342018bba355c0a686f10d521ab404686630872015c0dec80d0795053e0a6808d0df21bc490185470d52198c33293df00ae053c2f585dd053619120a7cb590e6209644af414da532355c29d93df037a02341228201029a52ec480814f0226247a0cdc34118cd053e382864d068e2bec51a95df0b06066cb04814f12261bca0cdc64d0335053694c8d5700ae1c4c046864d068e160c3878965047e0904137814d17310806046853b25324f7c21c82012532355c02b864d101a1c4c12c89648567438c7f49123224a1d5c87b4201848a193494c8d57037a01e4159825909821e1c265853b27be0234480819b05b628d40a482012c121c8c0b291668337066c16d8a3485670a1c11f939b2941091694c864d07cd071629a8002837b023432681bd00f244b416d86ae837b14ec94c93df0bba355c32690bd00f21c4c0f981fd0c0e54f426684cb037a1bcc36086ad2742502c3918245120256c40bc41bd8c9a3da4afe856280f3490c361854525321bc437993df0c1e22d2024c079009215d4159968f0b21063668a88851a1101260c685910092015c00c8079037a15fc52b83ce837b06342c88053009e0c5403c82b70032071402480570496022c0de951524a616cc1e7854f146a063c62881cb1ea2080c680862d108e1f6c1a88b6c879f2cd426942198ade0fca0e2c1bd0315063603c824101164a643f581c529160adc0c68a34838b01e494c82410116315403c808b04824a643f583bf0de21b1437c83cf0ea65a9203cc0790be60f4ca7285910032015c029804f10920c546b582290432022c39d81bd122624b203cc079056e07142d683dd0c9a4c640c545ad856e071400e80790482164490984591fa600640248315037a545400885d10b5911ae9f392af0de107161e98079011617d40e2856b08d6063c9d3859088d70f4ca7241c585664b9cae68590837b1ab45fd40798e2243b49ed8675003a01e438882b727b610ec32694b3263254543d69299269e11ac3628469086e062451783d3253e092c0458a81038a06f4a9883b12816262caf88157062224dc10083e10f822cf49328bc295030ec442f82a3079e57e203cc079259a164402780530092006438882b727b60c549f095150f5a262e56883b1054646ac50d900080f34b342c8804f00a6012404586f924061bc414986c500f11646120801d04d511d63619385031624bc97381050a7611d42c889190e062f747c645918b221f3223ac18b25ce14ec4978105003a1b0c9f0859f005a006422387cd04d6101404c83d308e925261e883f11292047a3aac5ed13161d5253fd2ff0e16447253cc45f07b929d609282f4907b0f44389827d0c9a5a4c15a9199112222c4406830f25fe145c41e914725150b3e1288660821b0434aff400381d20bac001400b8f1220142d585350016) (q (ReplayFast.packedGroup 6 0xce422e92e703120fcc30195cd03f25a5c033c6ad037900369478003a69e049c9d886f30df2161448980030166019a001c12727621be42c2864d0cc6355c125892f24a24e6c00185f30bd618ec31e8519001a0a5c07183b102f605e41838f51021a259c137417b86ba4302071c64d0cc610ec59c892f0e264dd4b63839b0e4600748608d52801b049c928864d0cc6000c21d85eb16721be431e863b0be624bc6ab939b0e26459c0069375077e5b1c3918381051605fa006c1270df2161400186310c7a1bcc9d88913001a0ffcae4400d824e193433180030df216142f985190c7649448b384690c7a4ec46ab824b125e4e6c389872310fa05ec183801d021a259c8638a45290e297a001c1270de64ec437c85851226075c497864d1aae49449cd903909261c4c39d9025035a1adc1d990ed076e0ee421d870f048a138c96682470b9a1c941be92510cba1b8c30e91672b1e0a5c001800d002212fcb2381e508ee1b2499f80e305da1df415985a709763f02159c2b318e911de2538fcc85670bb407191c101262a420f2c4a71ffa14c47fb400d8022129c25f8f5280070df41598003202a003482b4003800611dc8034003ac8e079424685350b5642347c38003211d123687d90a5225e42dc17680e3021e1a020f2c01103ca43ec897848d216d07967ca84ab1f7e3ffc7e882f703c9138e2c28913125e1c8c40995c8891b0bb40f2c0e303c911de89b86a6801b3d64828800d206d0916389864d0e7606b435b83b7024e49449cd892f08761c3c37993b10df21614489855f21da198c31c8635031207f439190c1073605ea0d6c1270c9a198c92883e6824f19349d88127035a51a4331857f00f21b14b4887530bd6191419c8602835b0914093d51525f219346ab82950dde3da440d86c50c9a198c92d813280cf0fbc9fe406180c2019c093406180c206b2158c73b0e020f0a0d6c5ed09d61e54aab936b26e21adc35a8661033a1c2436389130ad6178404e81ac80c313ac03042ad8e6e1c3a030c5ed0562018439d93cf076e0ee42f290b10e0a164c1568f5f0a4215e42ba857d2042518c236804b09ce00040fe81890ba205e2156c5ed055a0ac4030873b077217948588593091a1d6c27180ad08ee01442bc8575031214a2273d0b10e1250b2271c0f70afa1be2246c549173a1232158c08b0bda1bfc39b87010df62edc2f082b109c63d7a158c6ff0bda17845db86fb0e021cdc04582b109c715e42b594ed22590ac637f959d055a17b43c142ad8bda0f4430d82b1177253948e587d5065a138c17382df01460ab4000856b0de9138e15885ed07a21ceca7291cb0faa2ee430d84e3055a0b4c35444e3865a1c041e887d505c6111405186030de50cce6068d2904122ad2158c61b07a217b42ee84e306661cec1e88701065a40f49f783c90ef2028c2be82b08667186c27384e30bba02342f683d1005200541a688eb207a0f243bc8333055a028c1738a490bda539441294b08c3717b4678827c85630f4417182e70a460ac44804271932a09c22efcbaf0d1a2ea22d0c5df228d0e5e1cb8b5f16a64a6422591cc84d3193488e825b04d25a1c278802e872f0e5c5b48b7b16be2d4c2dc872710de20b49ce89ad16890e5e5b48397164a2dec5af8b530b721c9c437882d273a2d1443a884b1496186c22585a116e65b5c804439796f62d7c5a985b90e4e21bc416939d168a001c1cb8b8916f62d7c5a985b90e4e21bc416939d168a393c00345a196d22dec4ce80650b422e224cecb691b962e224c5cc45253121ee200834510f5256e8a8929892a7501ca62491f811a1ada483c02d003209aa220d67b088123ce4838cbb1972247c56f82b510c232d44798cb318721a4c65b491f92662f3c0dc891f196e24cc5e7899f12a632e444286930d3e32cc65a8c1d0e2630cc6ab801d10e252ec1258b4d290e0d346538c4f1629254e65d893323722f3a499c907197200745a6891f196e0c5c65d895312661a6465949538da61a4c65a493392820a9c6ab824b1ed9247e4838cb90576267c65d86c3224e32d44798cb30c9a1bc497c86630a1211d2483d3f9197523ce3468cb70d1e32e45178cba8f5b1eb4186958c916b1814395830f0e91203e8748671226902de02092831016203c8c1876f016e575a27dc4fb012d1f3e4398c790f9d22c64e2861090d700541a692ff015903b607692269093128c00847f380723faa37bcb4b0ded1fbe2a680da86b30d647a34787895600423abc2c310b51d5625e8010873314b41cc46af8e224f6a354c56b1ebd19a609b94868c5b0a1c910461bada227bc5af4565999630245c38ab1264e34921eac5b723610cc63bc80010c3506c68c48b8682b33ecc0ac403f866230141ea8aad0aca331c01f862d1a4100fe2b2803f0e260f440728d0c807f0f545568cc70aca34b4334801d170628fc7d394310896114c6248c530be24964047803f036119a669083d5155a331c2b28331180a18b600e8b83147e534499387e106221e94b55808f26b500fe0c1803e8acb00745c18b0b07aa331c51f8331180a0f545568d3b1a1a3e9c1a987e10fb620cc3fc859d0b661594101820900b234822b2c3d5155a0cc4602895b1ed632440338d3687ab18b43aa8d0d0a3a065c2f7866916161abc69686a91a6e0f4c12883d507c2159462493a72a56398a3aacd0d0e63) (ReplayFast.packedGroup 6 0x14042d181a90e2215ec040808525aa08243d087a5232e1ff41a884170826092c18883e121aa0f4444582e70baa174c0e490ac8a0306a4018844f010201fc28087e10f4a4ba447945018062534447941a9889e15ec4ab85010352280a280d2d50f42465ca6889b483530f440d485a2889f02ac46080311152168c388808500fe228444585ed113a229436385cf1132464422785550a011b1e9e885a28d8b4b543d3884f003a43542fc88ff0b6a5312357c01d11f51aa600e891a8c9f06b44c645a38af625442d18a2d015622ec03f80830d52238c97587cb0f4a193a354c9e70b4628b403e808500fe1aa43d18821146e09f4018899325b627f2354c0ab1176193e040807f0c9d168e4f380ab117615ec4a885a313fa4b5403089930f462084042807f0a06153c9738a368b47168c4f3464f935e4ba432745a3806228da055c5a30156238c2d1873113cd02ae2d180ab135a279a055c5a313ce0aec1e9807d0102021404185ef032e38b470d84ef0d5a0adc15c885f01564f744cc45a38b460ec4ae886a922ca27b2354d5d1010a173c35789d71336258ca8889868a1b143498d46a7a5fe0ad41a683c7080a05ea340c01d11d90e061c0911c8b470f4cad9457b8af6168c320c5cd2659168e51b857b0062279a2bdc57b13ce01f41d7894513d915ee040807f0c8215ec388932d003a168c12285cf137a25a4479946f197a17b4454898925d246748c845a3803a1c442d18cbd1181168ea3785ed123626d499685b3010201fc09492e90f4220bc2d193310b9e36b44c24501aa1a1402330c08500fe413481a457b8c8228da2a2c1970bde0f6403e8081010a01fc04193cf1ef21c0470c8e2b1b2a15142bd86ad01ee03e437a464f803a2452320c641237200741e683f12ce6273c32788bb032e567444183c70d5a1d1a327c915010201fca1189ae8c8346e44fe463b800e18ec2748065000e18e446886990d1e1cc4320801d0e4e21bc416859b0cbe521c59f464198c64c44632463b8d321a3c04880650c7218ec31e864115d62bb48938af08c831cc466d886119a918f68bd85b925c518ee00380650c7218ec3988cb110c232aa31dcae708ea2b8a31cc01d0c762c54a44863b162a18e41228b63149e2d5c4d3886f105a2db49ce89ad169118ee15d87250c7609440348699000e11d462194868c77007415d872500d21a640038475087d029e2fa8f730a46029c31746398346033603480648197022c04680cb019a1e5a318ca77178e0824641462f811a1d3230dc6b32c4a1ada302cc091a4a4d6c55845dd9baa1cea0f9c1f30fdd15f604990428af70fb41e2456b818a481202fc05f25b115a67b892528acb1244249802d0f91158655781291991157e3a9894e8a871a440084533803a10fa294c961154d14667bd90bb2201144e34c803e89cf182c5de961886031b3c06d874706021bd2271c1df0a72219216ad3130b350ace8cb867482b3056416a82b2894313ac45892dc891f1c6439481630f81123612594d884df1b0413741ada76206b2076c1dd01d912162f8856888ff0f4c51e447784762e62234c0f921090d6625a87f2822b04541ac414d8e3e053222ec3df1b4100860148020887f0e5c5c3443b8daa41a20ddc97f037510c601b91e087e717146c543db8e0a31aa1afc60b06bd0f2e24b843e877b1c4c62743b799e212821d3c65909090e0632983da86bb0494af04347a9720d0632693b1223a3ecc480883d2d0d0cfe1d5851285ab0f5c1f88346848b0b545b8824510c22dda183c3fd12710b561228b7705aa2dd4349805d16e50b569fc8b7684433e348da8220856756a41a0424585662ccc1228b750b9e4f445bb42b385662dc416a869516e50b561228b75145e2dda159c2452d2a2dd2137c71928d618ba122c26f16ee09145b882b305aa1a4c5b942d58c9a2dc43618c391f224c943da8247139a199451d836085672ddc1228b710d2611d45b9426f848a2dc43478b6e848b2ddc4829127048a2dbc34c8b72848b2ddc1228b730c961c9438e96890da635942a18d57253253ec34284c1213a0a1c37b8c58848b24148938b76845f1b4c3da41f988b64ee20f6d3db0dfa11fa0ecc7130c9a133465e86e4835b09a41e54195803a1592033c48f2b22193c33140598e3246ac92693b92ca6130c21b94e2806300c4302801e806300c40ca85cd00b100c60ca95c100b2172c03384310062439a033c1ad032a57049c88067272206b40ca95c10bd601642e58605106e076438285e1140e172c210857b2631076641b83bd27220654ae080590b9622d442181d90e2610ec38741e595722b94a198a4083b3065456b8058838f1a5400841bd874e2a3a0d6c605106e1cac3a5870515a60efc3594195a72218140ca87490e961c1456981ed045e10820cac22f272218142f5819511fa0c3c0ec873f0a96190416a833f02e204ca0cac1f1035a100c2f586050e561c142f08ad52722036c0ca890b159e172c50441678236059a0d6c605035a1cac3a5870515a60efc4a041ad845e08742e4417b884214ca093c5490ec104360dc888481c74b343d640b3abb61992033c5850d9d00362b08b188007000c2bc86f9065a003408080030be21c4c32685790e764ec433196070de2071c22e83f32d2e07c40f68066801b193400193250be215e49d89483001a0cb433196070de2)))) (q (q (ReplayFast.packedGroup 6 0x387c92a83bf1d31053e15d836d029e07041468ecf02c237f20e0ce7b1d16286c74a41af80fa077c0d580e124921dac3d789d90eca1e2401d806d0ed2016c29c842b09c650dc17c82fb08221fec3f4818506da053c0d781c11d1e05846fa41c1838207641468e9883b30efc1468e1e83830a3475d41af9dae3a6c1df8e228353183c3a540b5911a0d5a055c6712229020e29f888681032974a18407f968e29340498ab880fb02ac034808110de02ac03e87270d261a7c0d7807f010602d443088cb2732262c56e40b5810601fcad588e6810701fc03e80ab0d2606bc34c88db10c2285203fc07d015602d40408693035e1a643fc831708220f8403f93af142901fe05580b501021fe403e831708220f8403f808325d61f1c34981af05664ebc354407d815601f40d48931038224ac34781af224e24d20e0c1a91262020443780ab000624a44d38924835302ac0e081af0d1e1a5c0ec81a9142a230c008892f06920cb423a41a9816a10346ab9299068e000c05581f90352239c465871b08e907e605586a9003a4b9c23a857511e106a60d48d5683b302ac0e081af0d1e007450681d9072d06a612581a8838302043f381c11462595c13689ea8383194c05a807d2622433c89388e70d523e6450a8003099a0acc50188c10f424b5208fc81510cd03d62728a010d610216a268098810301f4042811f0102260c13e899b0103021408f80ab01ea02040e089db039301a4003408181021e7c03f8987003a23d49748731113903d608f80f50cba193c4c340f581021e7c03f95a9038203d497488a6838301f413e411f823e355c12581c10392020403f80b50f8a020c975824b058a007418887db0f3e099c0fc88f5130e4ba41ab835d113907e612c826701021e7c03e807f03f2278448884eb12be4ba4ace88b683f30204326879f016a02ac392807f0006198c4978a7903f24b54974824483f3018445341c1823e19343e2879f016a02ac392807f0106260c46992eb058a26ac188800311e6198c96a892f14f2228208fc7c500fe020c08f81c1023e1f1405a80ab00fe020c0e48f9d25d6007447a890300c20e5a0e4c8cf0392020446b879f00fe4ba44d6888e823f1f1405a807f0106236c4c692eb13b601845064085903a1f1405a808500fe020c08f81f90456355c46d92eb0592283428183110a9e4ddc50a422b8fb61f14125822b003a0d4446241f989ea094c12581f884a702ac6ab80990e62276a0fcc4f50fb600741a8807d121209a4481411f903a02ac2bd8413023e18ea0e0c8d31f3a1aba08fc9b50062266a07ac01d120502d607a80ab021a02d450a811f00c603d208fc11f015603d40e080b5823e02d400e891103b3355c12582610352237a05ac0b501ea02ac55d93052b56355c03492991352454430a9209035e2b6c33041a980fe020c7c9411f81561a7c00880b51372047c055872700d203d42de85b9175623ca05ac0ab01ea113c44281a9023e0f3405a8a0d0e2603944fc89a7139502d605580b50d2606ba05ac0ab01ea113c442811f016a270c34f89a700222eac4f840b581ea0f3438980e50156355c12c807d04ce257c325962f0e261c940ec8c2b0ba2094c042807f2632567405a905283b3355c12c807d04ce257cb1783cd010201fc9cc81f910e22034475819f077a0fbc1e48a6b016a0df427786ad11aa409c373901a835302ac07a81a900221a5c4d481ae835303d456280f513522e5208fc0f510de047c0d481d90a0200743cf84170a8915ee042807f26191516040807f1212268c97485451159140605589db158a22120ecc0ab0383043450641a9803a21bc3ed81b9035256ac3ed81c100c219d448141c18c9a02ac39281c10e264f3c040807f01060e740ec84470a02186c2eb90188a030764356930483b302ac39281c1073a355c32695150d6206bc56d92990cc22aec50e92568383000c61081d8835319d4488411f81ea113c0d4850107ae01f41f88949056a047cb4c81c1056114060558885142a007448d886f05971f6c33a422b80fe020c16541a9815622140d488db11ae21bc40e822b119e4b8446c803111cd08ae3898252835308ac00e81a8845702ac442886f0f8a01fc04182cb049614042bd87c5010601fc165824b0156221440e87db0132355c1ec85ef131a0d4c0cb92e1024a073c11589f08af721bc3e2808300fe0b2c12580ab110a1e7c0408d57135a22b497489a28a03355c4ed41a98156221443787c500fe020c0d48908889f06e407a4417821a02aa07ac0f5082701a405540f58d0201fc04180f511923e644a382b30f8e06a609b82ca81eb01f407a89471f6620f40d6894281eb02ac0328731128502ae2bd80ab0b464fe44ab40ab835202ac07a81c9803a231207ac1c9035202ac20988d925aa1e848cb94d111a502ae00e85a301564fe448d40ab8b460ec420981c90156502c8d58f9911e616cc38190ab271a27c2055c1c90412168c1d88413015615ec040807f1c8e36ac71180f5214d104eb1185a2839302ac00e88930352223c03f80831f26092c1288d57115906a60e487a1232e00740d480ab114e240ca68899a839300740d480ab010201fc453890325d2266a0d4c1a90d5206a42d180ab0af60074018889311da091496a82090f4a1abc3fe894b0d8906a62bd808100fe113c0d4893b25d204a47d341a9889e) (ReplayFast.packedGroup 6 0x521c2e18c9e822f045c5eb80690179048e1e98372817b045c5eb80bd17aa048c34f8bb28247048c08b8bd68247048c05e8bd5127a355c438826704b21a4c5e68bd317b20bce1a683bc82472f6408b8bd717a218ec0188bcc822f4fe45ec40bd822e02f45e8411797b20446ad58048817b02f4088863b17ae28bc5ec40bd817a4b345eb411180060444b118bd682232f4405ec0bd0d1e2f4a05ec0bd127a21745ec40bd803a2c74479826f17ae4c4455e863917a251241258bcb290d01e60ee82ed01da1ebc05e40498c9a198c9d886c3003a590c2238c390c9a0bdc09180551aae01241c38117219624bc51d82f3022222242778937052a05fc0f880788247590c22386c32c8619349d88d570cc61bc4179892f070e142429d8123126e07ec03c42f7a7621b0c45c864d0006174433184cb25cd0bce33191510de10b562e88498859b1b4c325834508020f6c9a542c98b8e23ca04ac9b1199e449c01f82c92c864b9c4978a3b0c9a4a6404a82cc8593287c4d8968f224e309423582c9147626c4893803f125e0b3614386ef06c10b2637c829505261f02163c261034651e439782cc80fb01f43e742c580fa10c215fc07d1a9501c603e8070855701f483b40bd80fa02f213cc07d102109b62a68743224109a60d28d1e84b72bbc67a8cf919b200c4671825b151e08247b587f90fb60d4412582511aae33aa12dc3d315de33d41348ceb003a2d841288cd9032e096a134ccf507a62bbc00e8b6119b2065c09b825b862e4994a61829a84a75344094949e849346e4096422b87624fcc096414d825a05340a7822b1a2208f6a9f8010845704b40a6814f003a08ac0088a2f16d6341c657834919fe1c6c63d844319b2115457c85b504a2214a115c0112a3208340c541f581264d920e4c6d106461bca0a7c1c900c6053a0e4c14f003a2da40e488851a0a355c12581f519ae07e454b83510fc220cc6178cac83f30f341f8824883eb07244428d051aae092c00e8b6919fa50ac65641c9879a278c1c6414f829e07d4008871b039234120fac14f2d1e00420a7c14f002207d40fc800308e907e60fa93b11aae092c00e8b692532521c656844b1832170ca188129056e33f42328a9683eb00740ec8b6915ee3414a448cd70b7232b20ecc6c328d211d20a7c14f10c2110c685868f1a09053e2888d5704b60d0494c414d829a56ac096814d029e1a644308f10829f04b49fc814f029906be346803e829f56ac683868d10c200fa0a6c12d029e4fe40d7814d187e2fbc0ec81f915f207d44a0420d8c9a4a6499293de83f32fbc0fc864d24ee4a64992969083f32be40fac2a7026e0a6a0ecd3f915f22fbc0a78d0729961a341f093af007d053609681af029e0764008814d03ea1a643698f1083eb355c125864d25321b4c9928c19054e07d20a6c14d0d3207e45f58ba3062e1a4c681965704da0e443fb836c83f3355c32692f91282092c9929159054e59440fac2b30f8e1a4c8a08bec83b304b4563869915e61a4c94c8af508be1c7436983dc835f04b49fc8011025a06bc1f883cd1aae0964a7f81d92a8a0fc4389864d279e4c942fb8633046617243a541d9ad3a315494c41af825a06bc683812d191e04b438e8f10835f06bc442868d1b6a00fa0d7c3951c9d053e00e93f916d62cc400e86990d26053c5b28b6727321c741ee414f803a1a4c3698b66825b04b468a940b025a34540a785cf188104be0968d15029e0e7c620412d825a04bc68481371962271ca43412f8e4a04bc658414f835e34541d8814f1a121a440fa414f835e34540a781d883eb4ea468741d9876200745b691ab19621c0c0e0c6630cca112c12582d4835f00745b6814f0d2e1a746878a0f1a11053e2d985bf28163452097cd15039231f431e8cda825b00745b6410982120b041618e968213395c15f8e58817722fc89d409589820f9a036c3b907661cca02fc4b7002100ee0d781df03560384924876b0f5e0834310876510021fb43de803b00da10343b480950576016c0c280bb2582017c084812d029e387c09781c10d5a3b1c29884e1085e10d47e48ec2825f1fb417b82dd07d204bc6fe414f8fda286c717828d1d160bdc16e83e903f204be1b49342825b077c07081ab012a49243b2803b00da10343b587af041a18840d7818501764b0402f82bb1dca286c75b4109857604b450d81091dc904b674c82f31f720fa4155853506d208dc11e8ec3205e0702084c2bb14363aa416082931cd5017e3de82bb1de23b4c71b805f1d660b041798e7505560a1c11e8e9480bf01f40448f39020a0bf41468e9500be0b7429281f903ea036a05dc07d030a06bc0d592490ed61ebc4ec81df01c208343b28789012a00ec036805b01760afc18991e11fc217ecb198109025e04b471b83bf1e0104be75681611bf104b63568ef7077e38b2084cef11d361ab477040bb835e077c0d580e124921dac3d7820d0c42025401d806d081a0aec05d8ee51d6e286c77840bb83be06ac07092490ed61ebc1068095007601b420887fb10761fa43fc882d0f8a06140d786210ece1dcc4ea89d9238e1d9442091d10f12103415d814f03b2042405d8ef914363c02084c07d035600ec085812f025a49942cd844d0e9d02ee03e82bb06de470c1638279255202ec30085b108f211ec95d810903f20ddc7e241f99c2a286c70641d99d76)) (q (ReplayFast.packedGroup 6 0x7e438b871d007e025402e8d2501861a3468d40c3812a08fc479405d8e2e0254381805d044e346a02ec717012a320c479805d01920cf49ce883110a20b3c2ec8b00812b08b402e87170e3a00fc38f87030e0a034c0c589b1037a0254660869100220704125825115ca0cb40e49435165e091c14280c317420b820e0c717022e017411680c906a21f843ed888310961fe41c78a82837b1c5c11680d30316032438f871d0e0606f44418a82837b00fc5ca8c250d22330416386648317017406487030382062c069822d0e061c1c36189190d6213bc0de9559125e1f34307889724861ce43bb41bd8e2e1c742a1803e83171c5c0de805d01a608b438e803f01921c0c36186b115aa062c2e884670022093432b418b8e061b0c35884ef12321c7c38e87170e0a2e54aac892f25ce2ffc3e6854f01722e8455340d3837a017411680c901a60be40d487170e3a00fc00e8883031634c4558957b13b9062e346818b154d0be638b871d220106a638187070351034e94c871d0e3e1c5c064823f18ce332c2ac82f91aae0964a50870321f208b401f84630616130c26583230e7a034c5fe841a8617355c12c94a10616130474786711e450c2e2ac8f3485f3174461e816314a108fe3bd80c90b3620d43f1867500b908ce03194ee837b017411687170192328c119871713a21c0c38281bd19ea1b0c35884ef125e24dc8558ba1151d06f62cd871718e6156438e803f0e0a20c44168821108e1a3442685071f4625c467584db0bf24be4ad6873f151e06f484082f8846731cc2258455253233aa116c7170e3a00fc11686910299025604a8664845b1c5c38e803f0e06341c0a6869521f201246884227a1f2012210bc14d15f22fbc54c855b062e3e3a0d7c69b0299017638b871d007e007402e843f035e1a345be41f98e061c14a16873d25b906be38b805d003a10fc38e80c90e062d545b08917048a06bc6ab929910e24c9412c826708962d1c40f930b0ab2136c4238b6b0c4a17e418941af96c200fc2e881631b622cea02ec717003a01740d7804916f906be00e871716aa2d84122871d007e1c0c36186b109b61a4459d871b25ce2d1cb3c854f2a1e554a0d4d2e50e7e23720c5c129246104ae34683a881931c5c0c58c43035203241d4871d035d00b66bf8017005a04aa064cd570e2e1c0c615871f003a4c940fc83ab00f616cc064826700c6089a0fcc1f904c24c520fccd5704961c5c0d48c2b0e064a64992844b042e08b40fc8116845b1c5c00e86f70352062c62180fb0ab230ac24b835104b61f7c0a685b51042220c5fe8506842f06a40c5871718561c0c99292990896265c438802b003a310c37b88f317ee2c04a19829b153e0a9c44188e883531c5c0c58c430e3e1c740f88ae90c762ed434995ab047a2b742dc85bd1265062e38b871d185601ec4cb85b30e061b0c973818b0e360b6c2b78a3515aa13549ef8405035107e62da8be48337241c2b440fb89d2066a031cdb50756018c0dc94bb2942298c11692f901f60a8c192841d12461d2a07dc0631aae0a54aae406383e24fcc01f806307ae4194194840925be0fe41fd887901f6228c21096b1050a0d8456a832680c707c49f9803f2aba1074031828704360cd4048842111aa26941b0406381225574463833503e2018c9f996a103f202c4af2865483f30244463841d064a0cd49f981f1007e07e41238e7d054219c410b83610e9626943ce421780c64fcc5038c89012207c421086ad042e087c34384f70a5213142be41f9812213e4381841d03f2086c21041f98e96248c35c41f183f208fc9d883cf06160fc41a381f1084627fa113cc1f18bd07e611f834707e25a74a74874703f213444ff822703e507e611f8d5703f21c4c0f885f7279d07e61a383f1068253a4b4e823f079a07c40fc860b1442036c11989fe868f08fc6ab8347079a0fc4a7f434784620d1a1abc5f10c8a18243ec4347847e4ec438390050aba062497c4341a9d61d22193c549201908fe0f8823f0553125c0a6423f9b6a08fc39296c4847f0eacaae41f187e223940f883f111ca062636c83ab03125514a7741f18e961834307818987562354aae40e387560e1c03d8c1e8193088c3c887e5052a30d2033c4cd0dc9016602c93330311016699980e300c2019c02c829323561c0c071837b04ce0ce4a5d9319047e0324489405980ce07c4a5d8327259a016414283b1054107c614a8299254e1992071c06727ee1c0c332829527f256ac03383371882038c9fb87030cc6123c50d9654833307c4ac440e38ac64c5a033c0030de61be4a058067099e03fc0b595bd27ee4ec43828a5b0332244a033d40b01c61be426386f30a8248649dc806681c70aa41d882a301c60a92191c80f0cde19b48724313833e2b8217dc3d112ea227c4b6823514e60ffc1e242f997ca082467142f7972e1c9c437882d087a2d4211ec23d19ce0bdc130823d1aae339a11ec23d05ee1444679423d85f218ec01f82f7047a2a2c1ef906719a908f617c8cdf003a08f45ae42f7862633bc17b8ce70d320bec01f4313862628bc679431385ee339c575803f0c721a7440d801085ef2bac17b82fba7f233ca11ecc9f05f633cca19845304790bee8f1803e85f333540188cf285ef0be417b8cee85f30aec0248cf285ef33cc17b803119a90bde01f801d16ba1a64673813719be) (q (ReplayFast.packedGroup 6 0xf4c04f80a111f2163c202890f0a45011e24b802500d20f4c04480130046025404381f1008e3ea41e980a10bea42bc04f808d069a55d41e480a503d902862fa80a1236e0742052c5f508421ab41d1408d8bea42bc09f897b0db6023204fc34b2d9502362fa90af027e03d4046858f014d011e24b802500d2025404480130bea008c8578d57010e0f4c0f8952b08da24844bf84ed06c61ed4046828506760a7c14e885f0efd0096009808907a6090c043801d0bea4e9ca67826a802702240118095010e0f4c024801d0026092c0128243008e1c4c3268267013e053402e869f0109027e28e880d12c9011e04483d30026090c043801d1fa6116418a809e8027022403480230c76021c1e9801d1aae027c2f78bb50e4e21bc41680132a1604949ca859d169d004e01180690c76355c04f8095010e2ed42f7808907a6012400b80192a56011c05280131afe16bc929401383e2194c3698012814b1c9400882d522fa49bc7e1401387a617bc02393dd00261a14140915d054a16bc0ad885f1c663b3c7a08d871cde384429282ef01d20784162408981124d3c0cb809e8113064c0cb8089012a1c9409f80a512f61b4c9ed82a90e26281a052c0a50112064c0cb8049013e0e1c94c871323be0f0460c409f80d2008c04a809e814b065c0348023012a355c04fc14d0c764c02046c0a10c5e0a149cf8a1b01fe0a7a043c2b507a6021c17296ab0656097c04f8a7f011a1a9a04fc2b507a6021c172825f2d560cac04480ce810f0f4c043809f014a1a9c067c193031e05ea04ac0490bf90216a43839680bb1714164402380ba008c018814d0d3e1a74682806d8e2643b202ec02300923ddc2f980310d863e349c280950e8a167c30583bf066208a4afd83d305e1008e03480310552021403280490e4a01b4819805d090a025400e8023019e519a04ac5f10d8615e48f884e706720c02042c01d010a19340018031019e0e5c565872710de06f46564085ad1e01b6018806d010a025400e80030e4a10fc067c031018b1a7c0a6409580ca053a042c06d0132017404280cf0062012420080950e8d02160188725003a000c21f82cd010902561a28049003a299c483887b0342165c35582ad29a901b6034803100da05240a0406d80ca00c465480310006262c04a4025804a004c3e1405d8062012402e8f8d1eee4e1436187450c160d7c1fb825d018a1de202ec0312b561c9443082a9140d012609a8049006201b400e871d0e2e01740018085087d017609a80d300da017438e801d031608f45a1863d16f1062e09a804900da1c7400e967b0d2e0d240084135809200c411640d380da01240698031003a1c5c5b540d3809201b4018871f003a034c09a414f803a2d9209ac00716c9034e00e87170e3a01240368003087e00c4042c69316cd01b602e80490e061bec03680852292034c33485b312f204d422f9293249e4962069c049010a01b4018871f000e334c37d871f009200c402e806d010a001c2dc939701a50216036805d009200c404281498b8a05320a0d1d901310216042806d00ba012401894870e4e21bc416814118ee0c7c0a641418e4e21bc416865f0b350216036804900ba00c41548d57049625e4a43406d810a355c024803105520124042800300da1c5c130824b0e3a00fc02e801d0df64a6422590ed21820e740a081291b1e079487a809314c90506558869514d901b602485f1010a4ec40a0873d0db21b6c036814f0c8901b60428049006201b44ad927680db01242f881410db602149d88843130228643818a1f0166210c15c806d029200ba0a0c049010a00c497c895b009200c438b8cd90e061acc15b808525f213949d880490282053e10e8b2a8283021497c84e50e061acc15380492b5617c427a93b100061c5c018871d007e017430e871f2c32191406d85f90e8203741ab814107aa05320a0c839107e1f143ed87ff0ec62e9c6888af917de53448a081411ed64bac127927c810b012438180850d861ac40a785f10af2139464c891d04c9053e04286c3009251a438b871d010a1c0c36186b115aa053c01f8011049a119c23c8f04810b1c5c38e8085140d053e38b80490062336202ec04900621c5c657804900ba000c018871d012b0aa404a40c9a64a025653785050d3e331202ec04900621c5c657805d0c8e021602480310551017602480311951012638f805d0c76021404a804903f232a2024c0c900ba0214393886f0fb61c7c024863b012a0d441258099110632a204ac05d00920324334404980ba1c5c042871f0c761c7400e8b4f16a20124349843e810b017438e801d029e1b8c04a967b00ba1c7c31d80950e3a053c04280c38d26345a042c05d0e3e18ec04a91e3010a334c4418a88810b017438f863b012a053c064872710de030c0c5882d26624644092814d10ea212c4b8820310de1f6c3d8808483171c9c43787db010a220c63b414f8e3e017431d80c9029e07c400e8397048a01245b28b210e4e21d443b884b0ffe220c1c78a46829f032402e871f0c76030c393886f0fb620b404a814f110602120a7cc77063e053a061c71f00ba18ec06480c30e2e1c0c00e818b009210fc4fb81bd8fb620b42cd936906a101262ec8048831707e400e86fb19f62d948f180d3a7b62a4a061c71f00ba07e431d871d1e220256064805d0e4e137c437405d845a) (ReplayFast.packedGroup 6 0x1cd404782bb0112022c01280bb10fe119c17e80110dfa1bec39b8711051e0a6476c84b3095e0f2c1268f3329ba02640b5848b05e902ee00887350e263c7c25784bd1e0602ec6be4025801a004438986fd0df61c4405f80251e0612dc2598d7d1e420a3c2e88689140e35ac1e540bf85fa0214006873510fe45f443190612a2a439a045c00d002212ac047800d00221cd4389849d0946022c7858d830177119c4bf892100961fd2045c00d0022129c24e8473011e1cd438986fd0df61cdc3888715004a35ec7308f0f051e17440b5863f0d123a046ed81d51c9619c40d58758804b041417e8085001a1c4c37e86fb0e021cdc23385090d6200943cd86ef14363f941f6821f207a109c14680ba8113023c00680110e6a1c4c37e808908ce21fc04584ab124202fc02581ba817f35c41608d6c8113023c00680110e6a022405f887f093a022a05fc00d0dfa02fc045917d0d6d02fe00680110936127c15d87350e261cdc388824d013202fc1608e6d06ce35b205fc7350e6e3aac1b38d70811739941608ea2811339841608e9e801b0034042c08b0dfa247a039cbb5075100360398013001a031c06c80bf0dfa1bec4c880851dbe0ad419d402581ae031c06c86fd004901ce00680730dfa59d2039c6fb0e2201cc94d8d14810b035c063821880e71bf437d87010dfe13bc4f440258f360212006c00d0b9622ac64d80bf0e6a1c0439b802512ee40f428740258e021cdc09c92b90f9a0f0a006c0bf00f61c4c37d87110e2a01cc49b8977001a17e401280890abe059c08280cf048a346c58082510185033e6a286211ab1030e6a382931a9d022649b87111a7a1c4469487130e2234d43888977126e1c04044839b0d1a00fca3d80a70ea6030a044c6fb0e021bfc37e85f90e2234544f487350e6e5624158878105fa4574061828d1f9e0222012c0250077004c58a402580260c4438986fd00d218ec6008cc308664bec9008d3f00763502006c073001a004c30c8d5c801b02fc039893712ee01ec067800d00f6033c95c8105004a353c14680dd2056357206ec6fd0df61d1434286132c7616bc0b687130e221c54220901f0a5204a46a140258736353a006c6fb0abe01cc4bb8937017e1cd438987010e6e1c4438a8747060600341cd8383070a51ec316802502ae110480f96a11cba177447080d384a259aa006c0730df61d1c3cd807b1a9e0a34006816101a5003603d807312ee1c4405f89370e2a1bec2af87470f36046c06e8d4f051a03dc181849701d604944708f7f001a06c46a8909f00ea1d9c3b981251bd60f941f1807101fe0b746f78e0b01ea364207fce3b1d12367c07ac55313a903ae03d807312ee02fc49b86fb0e8e046c06e8d4f051a03ac6e28dcd1ac20b746ec40eb80f601cc37d87470f36353c146816d01a7595cb1d40cf8e6a1c0439b86191b12033cac48eff05624c843e6934301ba384c16e8e91051a3baa067c39b1dd501ce37d807307364d02039c07b092e1cd437f8d4f051a0a4c03981ff03ee178c0a64073819e1c0439b903d0e021cdc77f8d891d2239c401b8239078a01cc9a187651c26474413a40cf8e6a1bec37f85f90e9203240ce85e281931c4c3888d150c763422061c8af1c8902fe39b83ab017e235410d842707ea2eac06140bf875601ec0dc80d7066a0ca419283370e6a1c4c37d86ff017e034c064879b1216176c3a280ce81a71cd438986fb0dfe2b540938549019f178477e40c99aea125c7718f150ede20a43b280eb01ae3b7426980c900523d3c0a884f51bfe0e640058eef0a9a3baa064c7130e2a484c6bf40bf81ae1cd437e86fb0dfe122434494a90a9a1b7494a85e1017d030e1d583350e6a1bec39b86ff11aa25ac10d8427224207dc2f180bf8e261c440c640b3895e3b62053c139017e1bf437d81050f36571419d40a58e261c4469a40a18e22333a046c1010469022638887131299021648586b0808f12f4785402d80aa47f2012c2ff051e009419d80c7020a58ea012c28d183e060402382870e26009412381b5005900961bf8024808f1c546424025865a009417f87350e261bec3808711051a0a0c143838508ba055c0348a071dce00fc1da812b1885009637d8701051a3e92011c01327f23302009c0690026011c01280230092019404289f301121b0c2404085803a011c0098025009217f439284410e4a0212044c06501863462042cc2d23c61462023c0470572004c024864d0ca2444412c8098808f1c9401181110c9a01249d88713004a011c4a092770db202cc3318447089620344b288e9041a30ac393886f105a166c06440479aae092c00e80250222011c01187251856521c042869305ed011e9d8864d0e26012424b80b3124e0d344b2814c804b012401286d325f2011c8be8d64808f189c36987bf28924e649dc824107ba118c17987ea804b01a4023801d03e2004c03280230e4a1b4c3df80250022017402494870e4e092c437887701321f6c3ff965b056e0224110869f28cd022603280bd29a22962023c01d03e2004c0328023004a004402e82452a8e2d3c59091f504e627ea012c01300460094b2c8065176a1c9c43a884b10c200740f880650132092c0ec8085290e0914aa38bde804b125c1b2814c8027004c4d6814d004a355c24b80130bea02241e980950046011c1178a43045e10ec32985f5215e))))) (q (q (q (ReplayFast.packedGroup 6 0x19c401f9383004902160048091001e125c6a7854f001a1c4c3888715015a3ae46bc8ef3255600d43b2878923a203b4220901f0252166477d84c702e63bd47248085038a0e248c9803e81db049437e86fb0cd61a243428809098e3a7477d81790612279408181f31dfd02b600481250122003c37e86fb015a02ce3448685098e18aa056c009001e1c4c3888041098e021401f8013129902163388d548083049404886fd09aa05e429e810311fa1f4c35940098122003c24b8d4f001a0a24004810302e605940ad84d51ac237446e68dc50a7a03a495582dd0eca37648e888fd0fa637b482a8dce8013353c0048289001e010404280ad0e260a2438a8497001a494c0158907057602cc0aa95e90346354405d8d731ade35a418c8d628177003405d8dfb1c82079c73c40bb81d24aac3b587af01da37bc16e8e3a816743bc0fe8a16815b00340b681611ac237446e68dd91ede3712042c0411a9e0024144800f0df61d24044816d010a3582044c4d5074e494a020c0091a9e02246b0816d0082353c0448d6102da0024007926d015902266a780090512003c24b800d011249b405684c702da377c6e88dcd1bda03a453e40ad8dfa135456a86b08113353c0048289001e0104042c00d098e05b46ef8dd11b9a07146f440419a9e1c4c1cd800f001a1cd438a84d524a6190c29e8ad50056241c7e281792bd256bc2c680f92d550026048800f1a9e003439a87130dfa1bec3888041098e0a243428d4302aa05940048d731d9a37ec7208e7901ce0b7475c80850c8602b476840099a9e003c02084c70512350c0b281550dfa1bec342866b01221cd43898711001236146b18d69011202143218d89015b310c039861f0b4e1a6467140899ad235bc6b1800d0df61c0439b8711071635e42148f8306d6051c08b85b91721021639a830f03fe0ed413640099a9e003c24b8041098e121c1448d4302ca055402986fd0df61a1433580910e021cdc955876523a2021415d808900120904169802f07560e6c089808b015a40ac1e240ad8e6a1c4c38886432af2310c0398699003e3452045ce5310d236f40d38e30801303a4006873705c63aac73b8df71c7e03e413b82dd03b6002474e81450c06169c757408990123522042c0530e261c54135823704ee3522020c6fd0df6549a007c01101b2021429e8d4f0022003438987370e2212dc50384b301120a243358d851ade05846b1839b2be205cc1d58d611ad2042c3c781db1af20c3c00796a90b1e161c20580f900260734b1384532cd5003e02087130e2a1874a6d917d085e241c6c0800f09f635c41698d5e810b353c6bd808907560212044c7130dfa1bec3888a0705121a12042c011097e3c3c14481611c0a003475e8e8105d6004425f8f0f00b603a41cd95f102e60b746ed8e4b1de6492481587651e2645f47f08f0680d71c4c21c850908dd012e38984c123f90096175827b0409003639a87130e2a0034008808500d6009418180ad0096152ca6d9263011235ec06388630dde439c43f808b05420b64483408b801a01ac0448011009600942a592631af612cc6c28735018e1bbc181808510c6439c43f8105015a35bca6d842f26ba19ac149816d075605846b68d610236358c02182d10216003c6b84089804a0034025854b0606021439a870101fa022404586ef0b16049c43f408985323b8c006802500960a642a5926301660042025c0ad004a01ac00687130dfa1bec3888689140e0cb437780891afa3c7c14a804b01750226012800d0e261c4450386ef00d6004425180891b0502b603580ac804b01ac01280ad851e0a346ba4025815a00343898711004a19f45034025815a009400680110e261c4450389b7065a00fc34e8b02815b03fca5440a7a2fa1ac2035c0a7001a45f439a806b10fe1ee428d80ad010a14f44bb8701024f0b4428b40ad814e00348be873500d621fc3dc851b24ce023c3898715120e02b207fc00d019f45f4496406b8e26003423380a700d6004406787b7097a03760638f0a819f0034053917d2a2a19f2053c00d0022011c389800d08ce13d40128011097a12ac78f851510b636ca023c06b01b1009600680110e261bf437d871505760094483829529620a1ca6e849101b1009615d800d004a011c06780dd24ce48648308019015a357c6bd800d00221c442598d850ba2573c05383ab1ae902b600680dd24ce00648309219002203ac25b800d0e22004425f80f50ba218fc31a81051b5e392c78980ad2b9e077c0d19389014d03d625b8f0e81d700e401b8e6081bb033c006801101a2482406cc0d906b635f206cc49d095635ea068cdb30956357a067c28f0532022c0678da9008a1432067c6fb0dfa1a2400687130e22281c37786b081170a641478105010a003437e86fb0e6e14f4830868514363f941f680d0808f022c023808985323b8a023c08b004a011c15d800d002202246c180bf89563c7a045c025008e0aec006801100961e64044c0f7001a1cd48be87b90a3602c44b9801924de003400887112786174425c404b801a1cd4af2804b22fa1ee428d404b85323b740068848808f003400887350e2636e40238daf08ce21fc28f8db308721294236804b1abd011e0068f88804b022404782bb001a004439a87130116009405d887f08ce02fc06380471af5031e25b80c3895e360a05fc713001a) (ReplayFast.packedGroup 6 0x37ec1bc8284811302140598009014e130402180df092e025c048800d0e261c4427a85730a2a15dc02581d701123b0472c8037259e310c34680728113012c0448e651b3614bc019807120f24b2c17782ed0cd616947398e5f24da39c2044c037040a1d943b388010ee600f44228db2810b02cc05384970012003404284f50a1214547338ec5011236da042c0b30012029c260804301be125c04b8091001a1c4c04280f92cc23d5402881a31e36399c762846f006e081421787650ed620143d78fef1e6215042c680db0c3a1afc0eb90751ca10216389923b0166002405384c10086037c24b800d0e6e1c4438a82e701923d6c04c80fd010a39646d28dd117fa01fc0698590810b37ac004800d0e6e0b9c02180a7092e1bec0858d9b010a09fc9f882468217002404c80a7092e025c00687110e2a2ff403f82a501fe37c46e4815b0d9a16440d881291c7216d418b821281ff1c4c37d87110e2a32fc16185912d424fc46e740fd801a1cdc17387110e2a399c7628db71bc60b0c2c840c9809600340d1806b1cce3b146db924b23f648fa035c7350e261cdc21c806b27aa03f2059c0090086037c39a87130e6e02cc6c084391eaa142403593d5019203f6a95889b03a9037e18680fe816702cc0068d73014e025c26080df01221cd407e80f92cc248242c680db03460aec30e86bf1ad2190c10781ff1af103f60598f4f014e13046be80091ada00346b98043092e357c06481a3247e1dd48f491db01a319ac13f8284819335b40068d731abe0b0c39b82e70e2648ec38887151eb602642c88d608167029c2608d7d086a14bc0048d6d001a35cc27a85151abe1dc401e40a7812e002400687130dfa1c440088a07053e029c27a80cf0192142428a86b10cfe0344059868a819f12cc25b8d84819335ec25f8f0e814f002400687110e260a7c5038011012e1bf4233841f0cfe029a04bc009001a0324008829f012e03643898711140e19fc06740b3801a12ac42d8ec10586399204bc7130192119c28a84f5016600240068711054a0a7c5038281002202440b6926b01a2174430e884303ae03f404b8d690956393207ecddf09563582064c009001a1bf437d87010e6e1bfc24b84c7008603f4085811b01920b7cb2886ad13d2172c09541279ada197c6bd40c9892e131c02180fd0216046c37e86fb0e021bfc09393f12ca227a42e58283019104ae3888f3d0191049e021810b061a150404880090e6a1cdc09392870256042407c8469144a143406d863f00324f740c8825682571c4c0958b070d322c42095c7111625049e08580fd092e131c02196510235042600681091b4a366c15e8da282370c34004800d0e261bf437d87370e221b8415280130e920dd4123828505be1adc00b96a10a1a04246d280851b35042e07e84c70e261bf437d87110d061d144a640ff8dfa042a07ec4c700860024006863501fa03fc152410b860a1aca07fc6fb0dfa1a0c07f83752d5d03fe37d86fd0e021cdc3a386b112b20f1207ec635098e010c7d880ed2ca214fc39a86ff20e6128430840ed80120034380873704fe57da021c009008503ae08187d281bf1bf429d85410d6102ee31a85d081671c4431f85d0815b00347608ef51c9a45b46d9405d802201742e040a5897e0042045c00d01d2012c76080af0b4a1b346e8408991ee00f2042cd5f197e368a025c00d01d2037c6d24043801a0a7a012c251164d00167368d851df63c8472980e905da077403780710eda14dc29787d71e7e3cac00286ad1d55003e0758d7b008635b2004c7130dfa1bec38887151a9e002402b804b00d60a24344800f007e26dc09d86b7055e0b4c2a0844b203e1c54389871108821cd439b9433286229d4294400f9a9e002414486fb0dfa015c025868900d6004c37e8a610d6100260428d4f0736010401283e100120494007824b0dfa1bec38087370116135429e80890d0a1b5c1e280a1a68611f40bc408980260222045c7110e261bf437d87150b66131c3449487088102166a7839b00820094004800f092e1c4c37e86fb0e221c5404284c702c205cc3448441203e00fc09480ad0176427a042cd4f073600941f08009024a1cd438987010e6e1c4404285190142220415880ed0789021600784d50a7a353c1cd8041004a0f84004812501221cd438087370e220214045803f05620f141b8818f01da02cc05240ed8df61d1c45995a481671c443468d10815b1c4c38885de81170f8439a86fd0df61c0439b868505620f14184934310be05e2042c0850e261c442948a27156902163888715034604a4b35898f144e2e2a020c2891a9d00966a78289001202440078d4f004a05840208085203e0e6c045925300563f12045cef30b323bea042c15b02c2003439a86fd0df61cdc342839b2686550c0428eb91de63bec7248e2501d206943c24085a686125c39a87130e221c540fd8fc5061e47fc53383b501f20aec0458d9704c501060ad816101221cd438986fd0df61cdc3888d7b1ad235e46c2837703f6166428c868526860c3caa18d67076a069413140258012003c01281250122125c0068e791d0235bc6f98e7f25561d944028041203e166474684c71d0a002c2568e9124da3a4a020c6fd0df602ca012c009024a024400786fd0df6021470180b3001a37ec6b180351c0a380c24b8711203e01042cc84c71c12)) (q (ReplayFast.packedGroup 6 0x40c035856f01d611da035c00d2d7e1cdc9d1815d20fa3b9a02bc5b70d99012e3ab8e7080873bac6ff80350032012c2d385ab1dce3b7426392190085012e01a8019000a1bf4388804b00ae16cc7938c2b02fe05f424b85830aea02bc6d4900f0eca1e243c68e2105b625b202bc005003200d402587111dce174426384cb1dba489476c404b8e2615fc2bc846700870044020c4b71db100d600c87350e22362401a8d63008236142d386cd1ac2010c615804b0c85010e3668d61000a1c4c388857f00e635d40b28d690c3e338c1cd863a8083362401a8d6303d200640208497098e132c6be8d7b0b5614d4941880b2306575c40b8d6080831c442e88041000a1c442e88571255a45f4a8a4041800a1c4c2bf8579002200de23380d8806b35d46c480190e6a1c440b0815b02aa36146b486431ac2187c36688f30b4a16646158d7d098235ea019cf031e1612946bd4019800a003437c400783be0842002c005000e00dc3758d58800f003400382a30756010c6a280051a7e00dc020804307361c440088713006a00cc698844b18463eac85980190cd61182019c00d000a34fcb3b8037000e0104021803305d601d43b687d706361c4438a843f0e2600d44118d30806b001469f803700820e6c00880130e2634cc347801880670034b3b8e891c760eac02b8035007200cc6e68e811b3e05b47aa80751d1a3a1c3b786230a4e4a7202bc06f0eda1dbc3eb882910e61eec73f8e91073640ac74982ef0a5a03c418e820700e1010e0068007053e1c4c38880050082004402b80431a621c5421f824b06a21f7c0b988512a9a1362021c713002601a40218d3280af003400382a2809705946ba4041800e003414f84970e2601040258d7b000a360ca588437094635f2025c0050186010600284bd01ba001425e8497017e1c4c003800d11de47f2007c71308ce1cd4007403d8e261c44b358cc0806f00346a6400f8f7221fa003c007000a003438987110e2a00f47648441010a0104007803704a20af46988ea7062e091c1ca8bfe80830014771803d800e010401b8d47001a021438887130e2a11041288d310dd6353201bc037000e00f41cd8246807b010400680070e6e0b7c3898711010a5a8201bc041001a0a92012c7130e221c540128bfe801359fc7344007801a35343358005000e002437386eb1e6e19fc77180051e3e12ac00884d3001a59dc38987370512003c01b924b259e1d9c794877308723d546dc82e7007a48fc27a81a327aa020a004c66b000e001400482830033125c00c86a50d42010e03281310c75006642c876f2555003e73482891dc500263898011018e12ac25e8f1f1e1647f433f84670f72015c79b84f51b7200247344007800a1c4c6c186eb000e004406384a31af635f423387b923fa19fc27a8d5f00ae36346b6800985de1eca003c283000a360c375866b0e26001c6c28009002634cc2e5863a8013361424b80051b061bac00687130e6e1c4438a86a51a62215c4028d75051235b4093957b09860b9c6be8f5523b63602003c091000a1cd438885b309ae122462196b919360a0406d4005801a1c4c3888009012e029c00280071ae63614093829f001e38f46c686e7184e34c2007c009001a029c00280071ae6049c14f84970e261c440428d310dce363408d926d01d9001e04b80a7000a1354004800d000e3b3472c8ebd0cbe0a7c007800d1cb2197c29e84970e261cdc3888ad5092a01cc76280190ae6160422b8da500d60b7c058400f89aa024439a87130dfa1c4471e8487050201cc2b685730a1e1ac43039062800f0024006829f0086029c24b8009000a003c074806f0eda200c04b84d501221c4c37e8711009619ac71e80070dce39cc78b865f0d4601cc2b986b30d6202648ac8305044a274a003c66b092e024437e86ff0d4a1a848a282810506001c032856d0d624eac8ac404b814e125c0048005001e1c4c38887150882021402586e705de34c496982511a8d021637e801300d216b4b57404b8012012c6a340798d1a144a035c00d00d5012e004800d014e125c002800f01d201bc3b287bd268e012c035c27f048d012e05384970e021cdc758830d0dc2046c3a183c28087025c6ad4005814e125c04b809100120034260804301be012c7368d851d9a3c8401b82050eca20140358f2b086a41e403c8fef0cd619cc79f926d000901ae0068ecd1cda1c4c39b84391eaa142403593d505ce36f4041c09901fd01e60538497012e012c6c2800d1d9a00247368037040a1d9440284c11e42010c21a90791fde19ac08d8f3e8097029c260804301be024400680b3010a02247a7804b0192039c720867301163b42025c7370012012c05384c1012e59840d180f901123d3c04280b30086037c24b809100f200dc10280d10ed61ebc06980831e4a28cc4ec8e4d001a056c15240838a7e020c2ff858c81a7068c07c81c31c9a321c4ec8ef5080e3c9203cc0e9034603e402d84c101be125c0488e650a5e034401a8dc9038638e495580790ed6397c3d7840713b239c2025c0891e9e02140598009014e130402180df009603240698e651b3600cc06840d3801a1cdc173871324763d3c06f84970e221c5401b82050ece1dcc0688db3058648fc0d18f5b013216446ef40d1801a034483c40c98012010c06f80a7092e00347608e59006e4b2c96785a90cd6) (q (ReplayFast.packedGroup 6 0x3c3c62580090df1009639a8dc91bca376c02e80090c91006601980051a9e05a439a8737006a1d6c0e783ab0016003400c8dc91ba2371c01282bd081e373c1df8dd8803300cc0028d4f02d21cd439b80350eb6073c1d5804501e602c40ba8011001600b40128019006e017200cc00d1d9a006415e83bf1d5500b60088e6d005a00de36689a10b6e589a01ac0051a9e05a40ba80330022002c39a87370e22075401a8109006e00e471c8d9b1cda06ac33c86cc80731cdc0028d4f02d200cc39a81d5001600f40ba803500221c4438a825107562d545268b271b2e0efc02b8018806f00346e48dd10586363a01ac0110e221c5457285911bca16dc57740339a9e05bc002400b800e002a00cc00d1df63b342078e528017004c38980110d3e1a7453486c11a650026389966e800f01ec002c00b000e001437d8f8c800f001c0028009003215fc006826d0de5009e00686f28017006400480050afe001c29f87010e6e0b5a004c009014a00242d980110016033c6bd400b8032002400287130e22119c2bc8c2a801300240058d848013001c004805f001649c4787400b800e0014006878b0c6a1be2004c0110e2600dc00880070e22002420c800b0962127c05d8f1e8017004420c80070e2202ec019400989ea003438987150f0e3c8476080090a2a36cc42d82bb058628e473240098e221744002800d0dea1c4c39a80270022001c31b8e4d00163c6c21c8f55068652c40838db31bbe002430181ab0159002e30e8f1f000a003476080e90e2613d437184db0a4e45bcaf98827085e24fa003c0050e261c4400c8035000e004400580390832119c2bc8c2b09563c8201cc00b000e004401a8039097e03d201cd219003100b683e8e6c8017001c389800b0e2200640028acd08cd002e00c802d000e002c0088035000a12dc38885d10072010429c85311e2e3c1c3608470808305cc72585710b0a003475e805b0dc6010478b809100fa3bcc18780db03ee389c0c2816d1bb5010600691388073011c008400b800e00d40068ed100221c4c25584b71e4a3c4c3dc843708ce3704a5884f50095001e016803500320014371800d092e001c26586f300163b4478987f101221db43eb816d02e637a472a88731dfe0c3c51a81f7030e38d2005c00d0de6132c26384970dc605840b6817300724aac048876b0eda1f5c360800b1c12377c72688731dea0c3c51a81f704d238a2005d2ab0eda1f5c3b4876501d2016c29a81c5001637cc6f781df10e60ba470184f31bed00e60068ebd1d8237ec6e885350b5602da003c00500321bec020857f0e221c4c03980390e9200b41cd863b1a2a00b400280190dfe001c26a839b0aea3d3c389923b0ade1cd437e85e3076e015416d80a0808300e40038497006a016c0068f3b1d9a3bec79080e905da07ac29a82790eca4aaa01cc007003200142b78583092e00d400680910de647fc47e830f146a07dc0208e0f1e76394c79080392419010600384d5000a00642ba87350dfe178c389923b0afe125c01a871502f23d6c0d180411c2637bc704861f175a3342020c00d2cba412c70e8e351c524aac01cc00b0ec9001e24b802d006a0064002800d09821bcc0038041061e00e47028f131d7a3c3c0f480910b4e03a451a814503ee043c7134039801a1bcc18786ff0ade15fc2c18735012223f451a81d703ee178c01c8ed11bf63b3472085a70c3e334201cc5750e6a1bfc2f191590072003437987f10eca1e240218e0f1e763cac718853123a60afc1b483eb1d19010e2bf85750e261c4403980fb08aa0e6c31d8cae8083001c00c84c1000a15d42bf802d006a1c4c38880410086380c7798efb0b4e01cc07d8455073618ec6514043800e001400680190de6130401680350086381475e80e905ba0e6c1f58e808087001400c80350982001c02085750afe00343898711008637ec76685a700e603ec22a8ca300d701a431d4043806a00e40028019098201040f586fb0e921bfc00686f30aea125c37187350e261c5407482ed241e01c415d85310d82066c56a8e670bc2197c68440418df61d242bf85750dc6003438987111da23cec7898eff05da01cc90786390cf5001e002800d00321bcc2608583005a00d43718041000e3b447898eff0fe21db43eb887302b63952020c37726f647fa003c0050dc6006401a802d0b0615fc00686f3000e01040ad8e48808300143718019006a00b42c1857f001a1bcc0038041006a001400686f3092e00b4021815b1c81010e01c81eb01d20bb403885310d82056c56a8e50808313040ad8e4a800f130424b800d01ce001c75e809123fe01d47798ad90ed9001e00680071d9a02443f891ff0eda2b6477d4007801a1c5430f835923da23cc122876b02521ebc00381551ba2103c6ec809123fd00b601a8019000a1b8c00680431d6a3bac0358e45005a160c2bf857500823b9c30f806f09823b64379835901221db48ff87d710e63b52037c715048a23cc7738eeb0e261c4476e85a500e603ec36694608083160c0068eb500b61b8c26386f31dba024429a91ff00fa3b52016c035003200143898011005a1e2c2bc8467008100b6008806b006a1c4c77384b509523b6476e802d030101ae0028019006a010c035815d1dce02940f781030e6a1bf439b857f0ade08d40a994f305b648e2035c00d0dfa1cdc21296bf03f6) (ReplayFast.packedGroup 6 0x7415a800f2d6a02dc021800900f601d499380ba801f003c030865300f1019603281a9022208ec88e806709e22252088c2b507a21c2c32c903f0221019609386e300c9049e37180cb056a1c2c32c8111a30e067c12a40658196447427880650bae225497f40df81c6037c088809f06a602543ed954f01b9048e00e8032821b007400440fd8c1e003203ec2b507a2516403e85d9003a01f41f0833f049603f400480bb0eba1cc4086407d87a201f40064005800a443a030c00500c101fe002807e823700143024111800a18c2087c005032904360028332821700140d8403f800a00fa084c0050cf5041e002957a820700148c440ff800a0cf207ec0051a2903ee00290b281eb00147bf40f3800a45e2078c005122d03b600288bc81d700144d840e9800a2fda073c005181103960028c6681c700145a340df800a2f1a06ec005192903660028a7681a7001454f40d1800a2ac2067c005148103360028b268193001457240c7800a2c3a062c0051601030e0028ac0817f001458940bd800a349205dc005181902b60028d3c813f001464b4083800a33e203dc0051a5101d60028cce80d3001452f4043800a2ad201dc00515dd00e60028ab880670014526401b800a2a0a009c005199500260028b8a800f13c40064005800e56ac002803d000f00240038d57049602b401d9486801302b40038669000e00242e280112532112c00980031aae092c22d85b9269e4ec40568ca119ee020c0429433062e49940198a908013004c0038003199a0024b4789c88013001c6ab824b002631a40568ae70006333415987c7001a17ac03a8063150a002408b40078026006c6618007000a0f4c9be85f30026006c112847f013e3422003c0070026006ca2b8d1c800f01a40028125000e010c05d801300360f4c01c8203042a27ec2fc8d0912de1c3461d4039824a00e2021c07b04460eac0bb885518ae005402140bb8036004c68e400580360012056c0ad002600745ab872710de006c26f8d92816f0f44197832107da02ce0ce83c680b7016cb5a911d2ba6019e1e8911d056a019a041c2310b96038a02ec05d010502c6275800c815f01ec1cd814b02ee05f42e590a7113e25d453887d081431784006401b821a033400d806b8bde003200dc06b044a11fc009801b001a027e1e981970a3a027c05040ad80260074b0940998b6e0042030cd350132330400e8b7d0252029c5ff80371a36018464594331f4e4d6c27e80b919d5025e7d381f480c300dc0068d1b00c2284c13e8096814f022c052c3ab046502869ee802e812f025c04cc089154d025e30e81a3012e022c1c94097998200745be81291a621874582808b17fe30dc9e98f6a81170f34037c06f001902261e9800d0bde015a042cbe727f202145f24087a532112ca18408580262f9a000c0010a15020e00086de80fb000407240758002311a039c001137d01c6000914880df00048d0406d80024f6a033c001037d0196000888a80c700049e7405d80024d3202dc0010e1d015e000873a80ab137449c82b5060e180c33b404b8bda0032023c0012209010e7e292368083159c00840078c8e001a01ec731001900e63d8800c806f00c400640078022007401b800714a62c5c6e18b9a806f2554393886f105a004c66183f3191a26b468440358002453a007d3b104fa06b2006c22b001e0032019c3e102450036019800d010e3452019c14d007200745b580351a0e2be412883510fbe208401b8cff006631ec22885550d2213fc1dd803e807300d468381af1a2100de006800121d900d6ad58033025a00d403189fe806b2be401a8d1117de0c5c0198c7b029a155c24b800d00da193467f858718223da47654035801a04443268066806700049ed800d829a003c0068cd9153200cc1298cae801b588c0064033803a0034007962316d5009e1498dd28033114c008400f802604b2006c22b001e00640068d07001a003c68a814d12fa1a4401f400d8066003401340338032003a013c00700ca2e8a007c22b003a00cc013800f1a2233f41cb91e31959003e007801d006a2c7c5f78be923c602f201ac14d006a1a7c5d34035829a00dc01a80070d36341a01bc01d0d3e2daa01ac14d0d3e00d416587f8806b33fc10495ab1ed62be2019ca970456031454c4027825a01a4013822b1a21009e0348027259a33fa013c069004e0534200800f003a4b345b58939042e16ec12d402d8d761bb2013c00f259a2fba007c3ab0492003c68a80258092257200cc1110259003e0f8812c801b004c097400b8cb600a415c834b013e4444a134009862e120a003c36900ca00160098aa9003a2dfc676920719850006003800b0012000400287130dfa1bec3888a0705221a12004c011001200342538edc801b0044004800f09663b62004c001000a1c4c37e86fb0e220024003800b140e1a141488ee68017000401340098012001c00094a9001a1bcc3898711140d002600284c922fa24b4000c0071a9e0014008817502d200046f284a70966377c0078dda8003353c0028025001a1cdc00c82e705be03cc0ba803300161cd4388802d001241f432180011302333a004c7110e2633040068e6d2c4e197c37c80091e1d00b66a7800502ea004402b8d5a804b0a5c0024019800a353c0b4817500660044005800d0e261c4401a8019160a2b94229802500ae)))) (q (q (ReplayFast.packedGroup 6 0x1c038810f02360c440db400b80060024299800b00c20d3c0018009020e0224081800d0025002e04480090006040c009800b001b4d440568c428017022400480030206020400940098016003c004834f011203d403481170176001c06194330896021401b801f01d2018412880b480170034005803300120d3c044801b14ce3d1c00680bd017e0c5c0138dd6803700c4006801b0012022402180bf28660c5c225802d003e027a019cd5700620024006801b0006018405f803d0212054c18b844b007e396c06886530b1100c60068009006204dc0308251017d00c6005800d800e006c04480090006003401b80b104c65a2401f803106a21a343f0806110660234991801e8063001c0589689007e092c3468164801b002400d8089025250cc7d3844b0252001c058804b01a20d4c29080f90fc2023c41992e9036616740c182030b6629fc006886b0eb6531c07e8a168037002400d824b00ea001c40a803b0191006e01880090112006c03a83510fb600dc3fc949311e500c618b80c9001f003c00540098112048c0b3801d011200c401980390bf20c5c004804f01e2091437b8952809f0074104803704890136058800d02821c240604003812a007400480890006025403a9433008500f6a1980890085000e044803d009a000c0278095017d013e00e804f013a025404181550086021c2da815b13b9000e001804c809f025403d40038896000c5dd8158809b025403a403d812a002a00fc0b10c9a012c33380d10a4202244864007814a00dc0448007012a007400f8039087e033403f824500ce0c5c032401f807a00dc0448007009e007c07480d3018a0c5c022802d829e0d4200fc007009e00f40448559003e033c034802d00c209441a887e301b220aa016c3171aae092c1a8829b0fbe0a9c3af802d12810116125803b84a2059200fc03d000e013c2ac801f018600ec05c80c8803f001c027803d01120114030801f0099013e01b8095012d007e1048559003e01e2026c0dd00c1011601e8093006e02240038095073a011407380850ab236ec2c392990996045c2da8dbe808b193401b8089000e0e7401e8093012a082404b8dab1b32156418b8f69113e3784765403d806e0224003801d119a038c05280c701bd001ead58061006e025400e808900620f4443082b50d7a024403c814b01f6039c55b96ab0f521234003402f9f6a002a00ac08300ea02f4998400b800a01f41e882b503a60f1c1e8813100ad001601e804f068a4bfc00293550016044c029802e80170014b55935505260014b5582b507a2013ca5a9355052a0d14065800b02ee04046bb82872c91002e0029355009e0d1497f803d0232097c0174005809e0d1497f82b507a252d4a148939019656ac030803d01b6002c7de8031009a005402280a900a2026c1fe80551aee04e438486b501421504b01800505f615447768edb1c8e3b943658ee0809b00f4027800b01b60d1497f82b507a252d4a148939019656ac01781210232017476f87032c92013405183fd09ca1ad42a0805b02ee0bec057904900e5016e147828b0f5101364ef814302ed00be1a292ff056a0f44a5a9429019604fc1c08edf0b420172005c34525fe0ad41e894b50196044c059804d005e04fc0058edf0e42016a06dc39b009f036c072959b007a0ad406583d101ee1ea455b804f00162244406802f025e4bfa07bc0db007a56ac030801d23ca00c408f804300ea510404f40db81ca00f415a93552d56036cac4851703f60a54149811502ed039601e82b507a2074c4dd83c70a8e039415a83d1078e032c0038135056a26ec0e9854707a203dc8ad80b1156d001e15a844503a6026c003880c81cb5aac8ad832b026a03da06cc01b08aa036206ec34f018603d4a3a811681a3012c058851a818f039409480d8817b055403a40ad806e02b204bc0970112034204bc0ff01ce02f406e80c703460d3c009810b012d03fe1d582330159001603588f3000a03fca184067848a019c21f4167803a03320b2cd5700c105861e982b707920f1c385968282b709440304159803201820a9c68d015900467c4801120de418483640478c8200dc0a98047003a055600481290085054e01b8074829f47ac241414d825a0f4ca96414b86220cb4194810e82570eb45c94033806603c601b8008813b02540044033806200cc1228209029a052c206803901e200240258095001a02c421f812f026a028418b870902561adc3588309057210840f1802f013a147a0a5c033048a0824018803901c652f43d287fd001202540a5414d848a103401880390306002404a843f062e0034071807f0ab201960328ecb1e96369a006c04b016200320a5cf6b087d004624e80108293156c008414788f200420a2c5bb002100362f2800c8283179c006413b8bd2003209cc4ef001904d60ce800c8263175c006412f833e0032096c197001904ae2c9800c824f165400641118bd6003205bc3ab016d03de942827081b710740cc40238046330a05bcf61040102ce1e883a4811b4ec40ac40318012025421f800f801a00c400740678ab2038a032c09502720074019807f019a08244b9808d2a7640b200fc6d30e3a007c3a385f907c218a43c98414801f0f4415a80650f524d546d080f7001e019c3a884210806385c06d4067880a02ca007c06507a2368439887a90622) (q (ReplayFast.packedGroup 5 0x442c38afd1e1a01ac7d9814c802328142fa83d3025a073c0b0804d0876217a004cd2710da3472003c2451542001c09480091a3a0064a184009825250c452e812926a202646724007800e4fe4001400780060ec4004801111e6004c003802300064ea42a18cc8800f000c000811700b2333400383172b562b9a009d33300050046b118002801f4b3400140078292001a004c00327f23292000c003075a000ca518001005a006c66680130003000400481c7004a00b44368d2e8013000400d8025005a504a000c003003600b40138015265a16cc3968703003e112c000801115650006012801f089600240168033000600041018015265a16cc0a4946d001d00060008017003236b4225802d003e022c64640178002112c00b801f0045005e001802d0082012ca374001803600b40008ccd0002004e0168025038e3322000c01b005a009c0008ab3001f00940168027038e2aba000c0030026092c0dc8025001e005c15080010aca04ca00bc1b9004a009c0bb80171afd004e00a932d0b6643d2000c00303724de48d58707100e4d0c00d8009004a0074b548587079a0f140a8800129c247fc97c80128037006c0014033838e348a008d48f21e9003e0078011000600cc0a483cd2a6200da008c003001e4cb40b5802500222124835959120d9003e0018077265a057c0b58009004a003c83083cd2a6210b48b1828f1fca0d8411e8819004a00b401385610029003e001802726f21d6c996815f02d60094016840d20de431484a904703b606ac070820b0f561dcc4ea84f5155e003c0e38037805a009c00a8ccd02522aca019c047005a009c00a88f302522a82018cf650f0e41b2017d1ab0005005e00e8016805b4fcc0014017802e00a409e40278446009a010c9210041009e096802700da0f64b34806b2779009e1ec932e801f000c32083371422003a00ac0152946000a012cf61000500560018f61014e005200fc0030e5a1c0c3314015802a007c00e8b89038e2e1200fc003003a01645bf40158006005400dd2cd079a02da00ac003294621b400183af000600749f98b88801f000c966800e802700a45338d7e801f000c7b0812a801b1d547c488491fd9002e9d48002800f05147c7400581aa46b2001c013021a000c1e6800d000a02fc0378006800b002c044834f00061af403d80bd005e092c1aa87e110660012006c045001a003a009c0a70005003e0758003001e01d2006c089000600340768043001f01240c48f5c801b04a4005800306aa1f8441983ab004a001403d400b800600260888062800b02241a780148007000c004853300160aec04480030012040c7d380f3000a) (ReplayFast.packedGroup 4 0x12ec15540138066001c001802d002d000600285f9005e0044145824b004600cc0038003005a00741f0800124be0d8430b8013004e34e43749264800b001c0178011051600b40018033006a00141b08016806b00bc008828b1cfa001c0168003006602ac00b4015800600b42c396a9225a163c4858a1f22fe012c09380a0802300440998007005e098400180330ad60052008c007005e0984001856509260044151402f800e1994381802e802b005443c4023801608f4003802d0006006c67b8025038d001e0168039006a001c2a18cec800f00e401a80070a86008a003c03b006600e40039231025200d42a18089155100ee01c8035003a150c5bf4039804a006a01ac01b004a00b40058033003616cc00e8d2f000e2e145148cc9047a0064918859b10da158441a8d390fc651dc1a88b0d049642843ee80351f2e54f44894015820a005201bd1090f0e3f52019c01f0035005e69181491a71004e0098149002d0016002931e804f09140a48b8080430964010400380b2000a000c001089100962e78002803f1734001401ba2ce000a00bc00117e50056000833a80270004601401180020e82004c3b10005001e001800700b234742a1826f1a45001e00e800711e60024008844b26fe17d49dc812d009900466938007001223cc1229431024a))) (q (ReplayFast.packedGroup 3 0x17c01b400d8002006c0ab815d2686072c003815f0016000c00e8f4308ce35fc99b8fd2800f000400d8025003e0044b54811d005a44b42b5800d2686001c1518105121604ea008c001003600940058005000e04ca006c00b0036000400f8025000e1594006815100520a142b58132801b006c00f8025000e0354b5482851dca00847a1800c800f00040af801a800b1244249802b01ae0542000c0390016001c0178023000600cc00d8011052a0a2c0b88163002a15ac77280011cfa00142958012802b004403b801b000e00bc133817105160a5412c8023006639f400a8ee5000a14ac00080138026051c86b909101de) (q (ReplayFast.packedGroup 1 0x6c0af8157001600140188095003a2e1466485610032003401b4003800e000400d815f02ae002c00280310006025400e8ced1a5e26cc0a3800d1fae) (ReplayFast.packedGroup 0 0x12003c00d80250006150c00180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35246 : (runProg 6 (evenMask 217) (s35246,get4 s35246 0) p35246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 34] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6631 := (m.poolC false [34, 36] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h76 h84 h93 h106 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s35246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z6871,(R u1 Z5 1)⟩,⟨Z754,(R Z4670 u63 63),Z754,Z754⟩,⟨(R u93 Z1592 93),(R Z5642 u63 63),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2427 u45 45) u63 63),(R u61 (R Z6195 u28 28) 61),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3899,Z7163,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z5018 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1790,Z5735,Z1790,Z1790⟩,⟨Z2659,Z6418,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),(R Z4282 u45 45),(R Z7734 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5296,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1946 u46 46),(R (R Z5822 u45 45) u63 63),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2953 121),(R u61 Z6599 61),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4514 u106 106),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1388,Z5409,Z1388,Z1388⟩,⟨Z2074,Z6006,Z2074,Z2074⟩,⟨Z3388,Z6757,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,Z6925,(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z4703,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1646,(R Z5667 u106 106),Z1646,Z1646⟩,⟨Z2463,(R Z6254 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z288,(R Z4083 u106 106),Z7268,Z288⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5041 u63 63),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1823,(R (R Z5758 u106 106) u107 107),Z1823,Z1823⟩,⟨(R u52 (R Z2689 u20 20) 52),(R u61 Z6463 61),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4330 u106 106),Z7777,(R u65 Z431 65)⟩,⟨Z1210,Z5346,Z1210,Z1210⟩,⟨(R Z1975 u118 118),Z5845,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3059 121),Z6638,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,(R Z4566 u106 106),Z647,Z647⟩,⟨(R u84 Z1431 84),(R (R Z5473 u45 45) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R u61 Z6051 61),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3454,Z6784,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R Z6993 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z843 65),Z4935,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5686 u45 45) u63 63),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u128 128),Z6306,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4119 u63 63),Z7443,(R u71 Z319 71)⟩,⟨Z1082,Z5245,Z1082,Z1082⟩,⟨Z1845,(R Z5777 u106 106),Z1845,Z1845⟩,⟨(R u117 Z2852 117),Z6506,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z512,(R Z4438 u45 45),Z512,Z512⟩,⟨(R u121 Z1270 121),Z5367,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),(R u61 Z5879 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3256,(R u61 Z6699 61),Z3256,Z3256⟩⟩,⟨⟨Z687,(R Z4598 u107 107),Z687,Z687⟩,⟨(R u93 Z1490 93),Z5596,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z6090,Z2253,Z2253⟩,⟨Z3521,Z6815,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,Z7064,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R Z4990 u63 63),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1751,(R Z5711 u106 106),Z1751,Z1751⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6370,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z4246,(R Z7596 u28 28),(R u7 Z336 7)⟩,⟨(R Z1125 u118 118),(R Z5271 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5799 u107 107),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z2876,(R u61 (R Z6547 u28 28) 61),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z582 76),(R Z4480 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1337,(R Z5388 u107 107),Z1337,Z1337⟩,⟨Z2053,Z5958,Z2053,Z2053⟩,⟨Z3337,Z6733,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R Z4639 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5620 u107 107),Z1553,Z1553⟩,⟨(R Z2342 u125 125),(R u61 Z6143 61),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3569,Z6848,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z6880,(R u1 Z15 1)⟩,⟨Z774,Z4675,Z774,Z774⟩,⟨Z1598,Z5650,Z1598,Z1598⟩,⟨Z2435,Z6206,Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3939 u107 107),(R Z7192 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),(R Z5023 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1797,Z5740,Z1797,Z1797⟩,⟨(R Z2663 u116 116),Z6430,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z387,Z4291,(R Z7741 u28 28),Z387⟩,⟨(R u71 Z1171 71),Z5304,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1951,(R (R Z5827 u45 45) u63 63),Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R u61 Z6607 61),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4527,(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨Z1392,(R Z5416 u63 63),Z1392,Z1392⟩,⟨Z2078,Z6018,Z2078,Z2078⟩,⟨Z3422,Z6761,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,Z6938,(R u65 Z31 65)⟩,⟨Z799,(R Z4708 u63 63),Z799,Z799⟩,⟨(R Z1656 u128 128),(R (R Z5672 u45 45) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6266,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z292,Z4095,Z7299,Z292⟩,⟨(R Z1044 u29 29),(R Z5046 u63 63),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1827,(R (R Z5762 u45 45) u106 106),Z1827,Z1827⟩,⟨(R u117 Z2757 117),(R u61 Z6475 61),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z459,Z4343,Z7799,Z459⟩,⟨(R u84 Z1219 84),(R Z5351 u63 63),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1984 7),(R Z5852 u63 63),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3107,Z6654,Z3107,Z3107⟩⟩,⟨⟨Z657,(R Z4578 u106 106),Z657,Z657⟩,⟨(R u76 Z1436 76),Z5497,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2198,(R Z6062 u28 28),Z2198,Z2198⟩,⟨Z3469,Z6788,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,Z7002,(R u65 Z64 65)⟩,⟨(R u65 Z851 65),Z4947,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5693,Z1706,Z1706⟩,⟨(R Z2506 u128 128),Z6314,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,Z7469,(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5255,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1853,(R (R Z5782 u63 63) u106 106),Z1853,Z1853⟩,⟨Z2856,Z6514,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z520 76),Z4450,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1277 121),(R Z5372 u63 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),(R u61 Z5903 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6718,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z693,(R Z4610 u107 107),Z693,Z693⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5607 u63 63),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2285,Z6114,Z2285,Z2285⟩,⟨Z3531,Z6826,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,Z7121,(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,Z4996,Z909,Z909⟩,⟨(R Z1760 u106 106),(R (R Z5716 u63 63) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6382,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z340 7),Z4254,Z7626,(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5278 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1903 117),(R Z5804 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2888,(R u61 (R Z6555 u28 28) 61),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z586 76),Z4487,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1341,(R Z5394 u45 45),Z1341,Z1341⟩,⟨Z2058,Z5970,Z2058,Z2058⟩,⟨Z3353,Z6741,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4644 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5625 u45 45),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2347 u125 125),Z6158,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,Z6852,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z6907 u28 28),(R u65 Z19 65)⟩,⟨(R Z783 u12 12),Z4686,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5655 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u107 107),(R u61 Z6219 61),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z261,Z4058,(R Z7250 u28 28),Z261⟩,⟨(R u84 Z1004 84),(R (R Z5028 u63 63) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1815 u107 107),Z5745,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u52 Z2669 52),Z6438,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u65 Z415 65),Z4303,(R Z7749 u28 28),(R u65 Z415 65)⟩,⟨Z1182,(R Z5311 u63 63),Z1182,Z1182⟩,⟨Z1957,(R Z5835 u45 45),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),(R u61 Z6615 61),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z629,Z4546,Z629,Z629⟩,⟨(R u76 Z1423 76),Z5441,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2082,Z6034,Z2082,Z2082⟩,⟨Z3428,Z6772,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z6955,Z35⟩,⟨(R u76 Z803 76),(R Z4727 u63 63),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1663 1),(R Z5677 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,Z6278,Z2482,Z2482⟩⟩,⟨⟨Z296,Z4102,Z7367,Z296⟩,⟨(R u93 Z1054 93),Z5054,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1831,(R (R (R Z5767 u45 45) u63 63) u106 106),Z1831,Z1831⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6490,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),Z4359,Z7820,(R u76 Z467 76)⟩,⟨Z1223,(R Z5355 u45 45),Z1223,Z1223⟩,⟨(R u7 Z1992 7),Z5860,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3121 u116 116),Z6670,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4584 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5587,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2213 u41 41) u59 59),(R u61 Z6071 61),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3489,Z6803,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,Z7018,(R u65 Z68 65)⟩,⟨Z882,Z4954,Z882,Z882⟩,⟨Z1724,Z5699,Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6326,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4212,Z7518,(R u71 Z328 71)⟩,⟨Z1105,(R Z5259 u107 107),Z1105,Z1105⟩,⟨Z1866,(R (R Z5789 u45 45) u107 107),Z1866,Z1866⟩,⟨Z2860,Z6522,Z2860,Z2860⟩⟩,⟨⟨(R Z545 u107 107),Z4463,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5377 u106 106),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2032,(R u61 Z5919 61),Z2032,Z2032⟩,⟨Z3318,Z6723,Z3318,Z3318⟩⟩,⟨⟨Z702,(R Z4616 u107 107),Z702,Z702⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5611 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6126,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3546,Z6835,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z7134 u28 28),(R Z164 u20 20)⟩,⟨Z932,Z5006,Z932,Z932⟩,⟨(R Z1764 u106 106),(R Z5722 u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u52 Z2623 52),Z6390,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4267,Z7669,(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z5284 u63 63) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1914 117),(R Z5809 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R u61 (R Z6567 u28 28) 61),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),Z4496,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5398,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2064,Z5982,Z2064,Z2064⟩,⟨Z3372,Z6745,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z4651,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1583 93),Z5632,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u126 Z2388 126),Z6178,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3611,Z6858,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,Z6920,(R u65 Z23 65)⟩,⟨Z788,Z4698,Z788,Z788⟩,⟨Z1633,(R (R Z5663 u106 106) u107 107),Z1633,Z1633⟩,⟨(R Z2452 u107 107),Z6246,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z270,Z4075,(R Z7254 u28 28),Z270⟩,⟨(R u84 Z1013 84),(R Z5034 u45 45),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,(R (R (R Z5753 u45 45) u106 106) u107 107),Z1819,Z1819⟩,⟨(R u52 Z2677 52),(R u61 Z6451 61),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4310 u63 63),(R Z7754 u28 28),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5325,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1968,Z5840,Z1968,Z1968⟩,⟨(R u121 Z3046 121),(R u61 Z6627 61),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4558 u45 45) u106 106),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1427,(R (R Z5465 u45 45) u106 106),Z1427,Z1427⟩,⟨Z2151,(R u61 Z6043 61),Z2151,Z2151⟩,⟨Z3445,Z6780,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z6968,(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R Z4732 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5681 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,Z6294,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z306 7),Z4114,(R Z7413 u28 28),(R u7 Z306 7)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z5206,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u52 Z1835 52),(R Z5772 u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6498,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4430 u106 106),Z7829,(R u76 Z480 76)⟩,⟨(R u84 Z1227 84),Z5360,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1997 7),(R Z5867 u63 63),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3209 126),(R u61 Z6687 61),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z682,(R (R Z4591 u45 45) u107 107),Z682,Z682⟩,⟨(R u93 Z1481 93),Z5591,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2245,Z6082,Z2245,Z2245⟩,⟨Z3503,Z6811,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z7038,Z88⟩,⟨(R u84 Z894 84),Z4985,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1739,(R Z5706 u63 63),Z1739,Z1739⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4227,(R Z7590 u28 28),(R u71 Z332 71)⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨(R Z1870 u116 116),(R (R Z5794 u45 45) u107 107),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u117 Z2865 117),(R Z6538 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z577 76),Z4470,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1322,(R Z5383 u107 107),Z1322,Z1322⟩,⟨Z2044,(R u61 Z5935 61),Z2044,Z2044⟩,⟨Z3326,Z6727,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4626 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),(R (R Z5616 u63 63) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,Z6134,Z2332,Z2332⟩,⟨Z3563,(R Z6842 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3866,Z7152,(R u84 Z186 84)⟩,⟨(R Z941 u20 20),(R Z5011 u63 63),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,(R Z5729 u45 45),Z1773,Z1773⟩,⟨Z2655,Z6406,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z364 71),(R Z4274 u106 106),Z7713,(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R Z5290 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,(R (R Z5816 u63 63) u107 107),Z1928,Z1928⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R u61 Z6583 61),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4509 u63 63),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1375,Z5403,Z1375,Z1375⟩,⟨Z2070,Z5994,Z2070,Z2070⟩,⟨Z3382,Z6752,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4663,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1588,(R Z5637 u63 63),Z1588,Z1588⟩,⟨Z2401,(R u61 Z6187 61),Z2401,Z2401⟩,⟨Z3615,Z6864,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z6874,(R u1 Z6 1)⟩,⟨Z758,(R Z4671 u63 63),Z758,Z758⟩,⟨(R u93 Z1594 93),Z5644,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2429,Z6198,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3911,(R Z7178 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),(R Z5019 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1791,Z5736,Z1791,Z1791⟩,⟨(R Z2660 u116 116),(R u61 Z6419 61),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4283 u45 45),(R Z7735 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5298,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5823 u45 45),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z6602,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4515 u106 106),Z599,Z599⟩,⟨Z1389,Z5410,Z1389,Z1389⟩,⟨Z2075,Z6010,Z2075,Z2075⟩,⟨Z3390,Z6758,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,Z6926,(R u65 Z28 65)⟩,⟨(R u76 Z796 76),Z4704,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1649,(R Z5669 u106 106),Z1649,Z1649⟩,⟨Z2472,(R u61 (R Z6255 u28 28) 61),Z2472,Z2472⟩⟩,⟨⟨Z289,(R Z4086 u107 107),Z7273,Z289⟩,⟨(R (R u84 Z1021 84) u116 116),Z5042,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u52 Z1824 52),(R (R Z5759 u106 106) u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6466,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z436,(R Z4334 u107 107),Z7778,Z436⟩,⟨Z1212,Z5347,Z1212,Z1212⟩,⟨(R Z1976 u118 118),(R Z5846 u63 63),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3069 u107 107),(R u61 Z6639 61),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z652,(R Z4567 u106 106),Z652,Z652⟩,⟨(R u76 Z1432 76),(R Z5482 u45 45),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6054,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3455,Z6785,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R Z6994 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z4936 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5690,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2503 u128 128),(R u61 Z6307 61),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4190,(R Z7446 u28 28),(R u71 Z320 71)⟩,⟨Z1088,(R Z5246 u63 63),Z1088,Z1088⟩,⟨Z1846,(R (R Z5778 u63 63) u106 106),Z1846,Z1846⟩,⟨(R u117 Z2853 117),(R u61 Z6507 61),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4439 u45 45),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z5368,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),(R u61 Z5883 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,Z6714,Z3257,Z3257⟩⟩,⟨⟨Z689,(R Z4599 u107 107),Z689,Z689⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5597 u63 63),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2254,(R u61 Z6091 61),Z2254,Z2254⟩,⟨Z3524,Z6817,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,Z7075,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),Z4991,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,(R Z5712 u106 106),Z1754,Z1754⟩,⟨(R (R Z2607 u116 116) u118 118),(R u61 Z6371 61),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z337 7),Z4247,Z7601,(R u7 Z337 7)⟩,⟨(R Z1126 u118 118),(R Z5274 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1899,(R Z5800 u107 107),Z1899,Z1899⟩,⟨Z2878,(R Z6550 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z583 76),(R Z4483 u45 45),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1338,(R (R Z5389 u63 63) u107 107),Z1338,Z1338⟩,⟨Z2054,Z5962,Z2054,Z2054⟩,⟨Z3339,Z6735,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4640 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1558,(R Z5622 u107 107),Z1558,Z1558⟩,⟨(R Z2344 u125 125),Z6146,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3570,Z6849,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z6894,(R u1 Z16 1)⟩,⟨(R Z779 u12 12),Z4676,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1604,(R Z5651 u63 63),Z1604,Z1604⟩,⟨Z2437,Z6214,Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3955,Z7220,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),(R Z5024 u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1803,Z5741,Z1803,Z1803⟩,⟨(R Z2664 u116 116),(R u61 Z6431 61),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4294,(R Z7742 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5305,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1952,(R Z5829 u45 45),Z1952,Z1952⟩,⟨(R u121 Z2962 121),Z6610,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4530,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1393,(R Z5417 u63 63),Z1393,Z1393⟩,⟨Z2079,(R u61 Z6019 61),Z2079,Z2079⟩,⟨Z3424,Z6764,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z6939,(R u65 Z32 65)⟩,⟨Z800,Z4722,Z800,Z800⟩,⟨(R Z1657 u128 128),(R Z5673 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2479 u64 64),Z6270,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z293,Z4098,Z7300,Z293⟩,⟨(R (R Z1049 u29 29) u53 53),Z5048,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u52 Z1828 52),(R (R Z5763 u45 45) u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u117 Z2758 117),Z6478,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z460,Z4347,Z7808,Z460⟩,⟨(R u84 Z1220 84),Z5352,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1986 7),Z5854,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6658,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z663,(R Z4579 u106 106),Z663,Z663⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5498 u63 63),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2207,(R u61 (R Z6063 u28 28) 61),Z2207,Z2207⟩,⟨Z3470,Z6790,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7009,(R u65 Z65 65)⟩,⟨Z864,Z4949,Z864,Z864⟩,⟨Z1712,Z5695,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6318,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4207,Z7470,(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5256,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1855,(R Z5786 u106 106),Z1855,Z1855⟩,⟨Z2857,(R u61 Z6515 61),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z522 76),Z4451,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5373 u106 106) u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u71 Z2022 71),(R u61 Z5907 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6719,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z699,(R Z4611 u107 107),Z699,Z699⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5608 u106 106) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u76 Z2286 76),(R u61 Z6115 61),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3533,Z6831,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7129 u28 28),Z141⟩,⟨Z915,Z4999,Z915,Z915⟩,⟨Z1761,(R Z5718 u107 107),Z1761,Z1761⟩,⟨Z2613,(R u61 Z6383 61),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4262,Z7636,(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5280 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1905 117),(R Z5805 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u52 Z2897 52),(R Z6558 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z587 76),Z4490,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1358,(R Z5395 u45 45),Z1358,Z1358⟩,⟨Z2059,(R u61 Z5971 61),Z2059,Z2059⟩,⟨Z3355,Z6742,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4646 u45 45) u63 63),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1580 93),(R Z5626 u45 45),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2377 126),(R u61 Z6159 61),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,Z6853,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,Z6910,(R u65 Z20 65)⟩,⟨(R Z784 u12 12),Z4688,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5658,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z6222,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z267,Z4059,(R Z7251 u28 28),Z267⟩,⟨(R u84 Z1007 84),(R Z5030 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1816 u107 107),(R Z5746 u63 63),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u52 Z2671 52),Z6446,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R Z7750 u28 28),(R u65 Z418 65)⟩,⟨Z1184,(R Z5312 u63 63),Z1184,Z1184⟩,⟨Z1961,(R (R Z5836 u45 45) u63 63),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6618,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4547,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1424,(R Z5444 u106 106),Z1424,Z1424⟩,⟨(R u121 Z2126 121),(R u61 Z6035 61),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,Z6773,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z6964,(R u1 Z36 1)⟩,⟨Z804,(R Z4728 u63 63),Z804,Z804⟩,⟨(R u1 Z1666 1),(R Z5678 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,(R u61 Z6279 61),Z2484,Z2484⟩⟩,⟨⟨Z297,Z4103,Z7370,Z297⟩,⟨(R u117 Z1056 117),(R Z5055 u63 63),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u52 Z1832 52),(R Z5768 u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R u61 Z6491 61),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),Z4362,Z7823,(R u76 Z469 76)⟩,⟨Z1224,Z5356,Z1224,Z1224⟩,⟨(R u7 Z1993 7),(R Z5861 u63 63),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6674,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4586 u63 63) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1475 93),(R Z5588 u106 106),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3498,Z6807,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,Z7023,(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4960,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,Z5700,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6334,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4215 u106 106),Z7547,(R u71 Z329 71)⟩,⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R Z1867 u116 116),(R (R Z5790 u45 45) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u117 Z2862 117),(R u61 Z6531 61),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z573 76),Z4464,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5379 u106 106),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2033,(R u61 Z5923 61),Z2033,Z2033⟩,⟨Z3319,Z6724,Z3319,Z3319⟩⟩,⟨⟨Z703,(R (R Z4618 u63 63) u107 107),Z703,Z703⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5612 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2323,(R u61 Z6127 61),Z2323,Z2323⟩,⟨Z3547,(R Z6839 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3861,Z7138,(R (R Z165 u12 12) u20 20)⟩,⟨Z935,Z5007,Z935,Z935⟩,⟨Z1765,(R Z5723 u107 107),Z1765,Z1765⟩,⟨Z2632,Z6398,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z4270,(R Z7693 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5286 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1919,(R (R Z5810 u63 63) u107 107),Z1919,Z1919⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6570,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4502,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1367 u25 25) u59 59),Z5400,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2067,Z5986,Z2067,Z2067⟩,⟨Z3373,Z6748,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),Z4652,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z5633,Z1584,Z1584⟩,⟨(R u126 Z2390 126),Z6182,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3612,Z6859,Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z6921,(R u65 Z24 65)⟩,⟨(R u76 Z790 76),Z4699,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1638,(R (R Z5664 u45 45) u106 106),Z1638,Z1638⟩,⟨(R Z2453 u107 107),(R u61 Z6247 61),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z285,Z4078,(R Z7256 u28 28),Z285⟩,⟨(R u84 Z1017 84),Z5036,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,(R (R Z5754 u106 106) u107 107),Z1820,Z1820⟩,⟨(R u52 Z2678 52),(R u61 (R Z6455 u28 28) 61),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4311 u63 63),(R Z7759 u28 28),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5340,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1971 u118 118),Z5841,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3048 121),Z6630,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z638,(R (R Z4559 u45 45) u106 106),Z638,Z638⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5467 u106 106),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6046,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3446,Z6781,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z6975,(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z4931,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5682 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,Z6298,Z2491,Z2491⟩⟩,⟨⟨(R u7 Z316 7),Z4115,Z7416,(R u7 Z316 7)⟩,⟨Z1076,Z5235,Z1076,Z1076⟩,⟨Z1836,(R (R Z5773 u63 63) u106 106),Z1836,Z1836⟩,⟨Z2825,(R u61 Z6499 61),Z2825,Z2825⟩⟩,⟨⟨Z483,(R Z4431 u106 106),Z7834,Z483⟩,⟨Z1232,Z5361,Z1232,Z1232⟩,⟨(R u71 Z2007 71),(R Z5868 u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6690,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z684,(R Z4594 u107 107),Z684,Z684⟩,⟨(R u93 Z1484 93),Z5592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2247,(R u61 Z6083 61),Z2247,Z2247⟩,⟨Z3505,Z6812,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3800,(R Z7043 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z4986,Z897,Z897⟩,⟨Z1741,(R Z5707 u63 63),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2551 117) 121),(R u61 Z6359 61),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4231,(R Z7591 u28 28),(R u71 Z333 71)⟩,⟨Z1116,(R Z5267 u63 63),Z1116,Z1116⟩,⟨Z1871,(R (R (R Z5795 u45 45) u63 63) u107 107),Z1871,Z1871⟩,⟨(R u117 Z2866 117),(R u61 (R Z6539 u28 28) 61),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z578 76),Z4472,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1326,(R Z5384 u107 107),Z1326,Z1326⟩,⟨Z2047,(R u61 Z5939 61),Z2047,Z2047⟩,⟨Z3328,Z6728,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),(R Z4627 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R (R Z5617 u45 45) u107 107),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2334,Z6138,Z2334,Z2334⟩,⟨Z3564,(R Z6843 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3868,Z7153,(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z942 u20 20),(R (R Z5012 u106 106) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,(R Z5730 u45 45),Z1779,Z1779⟩,⟨Z2656,(R u61 Z6407 61),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),(R Z4275 u106 106),Z7714,(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R Z5291 u45 45) u63 63),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,(R Z5817 u45 45),Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6586,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4510 u63 63),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1378,Z5405,Z1378,Z1378⟩,⟨Z2071,Z5998,Z2071,Z2071⟩,⟨Z3384,(R Z6754 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),Z4666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1589,Z5638,Z1589,Z1589⟩,⟨Z2406,Z6190,Z2406,Z2406⟩,⟨Z3616,Z6865,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,Z6875,(R u1 Z7 1)⟩,⟨Z762,(R Z4672 u63 63),Z762,Z762⟩,⟨(R u93 Z1595 93),Z5645,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2430,Z6202,Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3931,Z7179,(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R (R Z5020 u63 63) u106 106),Z969,Z969⟩,⟨Z1792,(R Z5737 u63 63),Z1792,Z1792⟩,⟨(R Z2661 u116 116),Z6422,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4288,(R Z7737 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5825 u45 45),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R u61 Z6603 61),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4519 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R Z5411 u63 63),Z1390,Z1390⟩,⟨Z2076,Z6014,Z2076,Z2076⟩,⟨Z3413,Z6759,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z6928,(R u65 Z29 65)⟩,⟨(R u76 Z797 76),(R Z4706 u63 63),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1654 u128 128),(R Z5670 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6258,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z290,(R Z4087 u107 107),Z7274,Z290⟩,⟨(R (R u84 Z1022 84) u116 116),Z5044,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1825,(R (R (R Z5760 u63 63) u106 106) u107 107),Z1825,Z1825⟩,⟨(R u52 (R Z2691 u20 20) 52),(R u61 Z6467 61),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z440,(R Z4335 u107 107),Z7791,Z440⟩,⟨(R u84 Z1213 84),Z5349,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,Z5850,Z1977,Z1977⟩,⟨Z3071,Z6642,Z3071,Z3071⟩⟩,⟨⟨Z653,(R Z4570 u106 106),Z653,Z653⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5485 u45 45),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2194,Z6058,Z2194,Z2194⟩,⟨Z3456,Z6786,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3757,(R Z6995 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4939,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5691,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u128 128),(R Z6310 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4191,(R Z7448 u28 28),(R u71 Z321 71)⟩,⟨(R Z1097 u30 30),Z5247,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1848,(R Z5780 u106 106),Z1848,Z1848⟩,⟨(R u117 Z2854 117),Z6510,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z515 u12 12),Z4446,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5370,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u71 Z2018 71),(R u61 Z5895 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6715,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z691,(R Z4602 u107 107),Z691,Z691⟩,⟨(R (R u93 Z1496 93) u125 125),Z5603,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2256,Z6102,Z2256,Z2256⟩,⟨Z3528,Z6822,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,Z7078,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R Z4993 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,(R Z5714 u106 106),Z1757,Z1757⟩,⟨(R (R Z2608 u116 116) u118 118),Z6374,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z338 7),Z4248,Z7613,(R u7 Z338 7)⟩,⟨(R Z1127 u118 118),(R Z5275 u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1900 117),(R (R Z5801 u63 63) u107 107),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u52 Z2884 52),(R u61 (R Z6551 u28 28) 61),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4484 u45 45),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1339,(R Z5391 u45 45),Z1339,Z1339⟩,⟨Z2055,(R u61 Z5963 61),Z2055,Z2055⟩,⟨Z3351,(R Z6738 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R Z4642 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R Z5623 u107 107),Z1559,Z1559⟩,⟨(R Z2345 u125 125),Z6154,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3572,Z6850,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z6897,(R u1 Z17 1)⟩,⟨(R Z780 u12 12),Z4683,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1606,(R Z5652 u63 63),Z1606,Z1606⟩,⟨Z2441,(R u61 Z6215 61),Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3967,Z7223,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5026 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1813 u107 107),(R Z5742 u63 63),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2667 52),Z6434,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u1 Z392 1),Z4295,(R Z7743 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5306 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1954,(R Z5830 u45 45),Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R u61 Z6611 61),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z626,Z4531,Z626,Z626⟩,⟨Z1421,Z5431,Z1421,Z1421⟩,⟨Z2080,Z6026,Z2080,Z2080⟩,⟨Z3425,Z6766,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z6941,(R u65 Z33 65)⟩,⟨(R u76 Z801 76),Z4723,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1658 u128 128),(R Z5674 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),(R u61 Z6271 61),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z294,Z4099,Z7301,Z294⟩,⟨(R u93 Z1051 93),Z5049,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1829,(R (R Z5765 u45 45) u106 106),Z1829,Z1829⟩,⟨(R u117 Z2761 117),(R u61 Z6479 61),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z461 u12 12),Z4351,Z7818,(R Z461 u12 12)⟩,⟨(R u84 Z1221 84),(R Z5353 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R u61 Z6659 61),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4582 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1438 84),(R Z5502 u63 63),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2210 u41 41) u59 59),(R u61 Z6067 61),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3471,Z6798,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,Z7016,(R u65 Z66 65)⟩,⟨Z873,Z4950,Z873,Z873⟩,⟨Z1717,Z5696,Z1717,Z1717⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4210,Z7482,(R u71 Z326 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5257 u63 63),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1857,(R (R Z5787 u63 63) u106 106),Z1857,Z1857⟩,⟨Z2858,Z6518,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z525 76),Z4458,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5375 u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u71 Z2023 71),(R u61 Z5911 61),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3263 u125 125),Z6720,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z700,(R Z4614 u107 107),Z700,Z700⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5609 u45 45) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u76 Z2287 76),Z6118,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3534,Z6832,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3858,(R Z7130 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z917,Z5000,Z917,Z917⟩,⟨(R Z1762 u106 106),(R Z5719 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2619 52),Z6386,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4263,Z7639,(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5282 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1909 117),(R (R Z5806 u63 63) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z2902 u54 54) u64 64),(R u61 (R Z6559 u28 28) 61),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z588 76),Z4494,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5396 u45 45) u63 63),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2061,Z5974,Z2061,Z2061⟩,⟨Z3357,Z6743,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4647 u45 45) u63 63),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1581 93),(R Z5627 u45 45),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2382 126),Z6166,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3606,Z6856,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z6913,(R u65 Z21 65)⟩,⟨(R u76 Z785 76),(R Z4691 u63 63),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5661,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2450 u107 107),(R u61 Z6231 61),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z268,Z4062,(R Z7252 u28 28),Z268⟩,⟨(R u84 Z1008 84),(R Z5031 u45 45),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1817 u107 107),Z5750,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u52 Z2672 52),(R u61 Z6447 61),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4307,(R Z7751 u28 28),(R u65 Z421 65)⟩,⟨Z1191,Z5315,Z1191,Z1191⟩,⟨Z1963,(R (R Z5837 u45 45) u63 63),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),(R u61 Z6619 61),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z632,(R (R Z4554 u106 106) u107 107),Z632,Z632⟩,⟨(R u84 Z1425 84),(R Z5445 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2128 121),Z6038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,Z6775,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,Z6965,(R u1 Z37 1)⟩,⟨Z808,(R Z4730 u63 63),Z808,Z808⟩,⟨(R u1 Z1672 1),(R (R Z5679 u63 63) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,Z6282,Z2485,Z2485⟩⟩,⟨⟨Z298,Z4110,Z7378,Z298⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5056 u63 63),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1833,(R Z5769 u106 106),Z1833,Z1833⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6494 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4367 u63 63),Z7826,(R u76 Z477 76)⟩,⟨(R u84 Z1225 84),Z5357,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),(R Z5862 u63 63),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3205 126),(R u61 Z6675 61),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z679,(R (R Z4587 u63 63) u106 106),Z679,Z679⟩,⟨(R u93 Z1476 93),(R Z5589 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2243,(R u61 Z6075 61),Z2243,Z2243⟩,⟨Z3500,(R Z6808 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,Z7024,(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z4964,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,(R Z5701 u63 63),Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6338,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4218 u107 107),Z7548,(R u71 Z330 71)⟩,⟨Z1110,Z5263,Z1110,Z1110⟩,⟨(R Z1868 u116 116),(R (R Z5791 u45 45) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u117 Z2863 117),(R Z6534 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4466 u63 63),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5380 u106 106),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2041,(R u61 Z5927 61),Z2041,Z2041⟩,⟨Z3321,Z6725,Z3321,Z3321⟩⟩,⟨⟨Z704,(R Z4622 u45 45),Z704,Z704⟩,⟨(R u126 Z1539 126),(R Z5614 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2325,(R Z6130 u28 28),Z2325,Z2325⟩,⟨Z3548,(R Z6840 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3863,Z7145,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z938 u20 20),Z5009,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1767,(R (R Z5724 u63 63) u107 107),Z1767,Z1767⟩,⟨Z2651,(R u61 Z6399 61),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z4271,Z7698,(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5287 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,(R Z5814 u107 107),Z1924,Z1924⟩,⟨(R (R Z2928 u118 118) u128 128),Z6574,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4506,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1372,Z5401,Z1372,Z1372⟩,⟨Z2068,(R Z5990 u28 28),Z2068,Z2068⟩,⟨Z3375,Z6749,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4654,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,Z5635,Z1585,Z1585⟩,⟨(R u126 Z2394 126),(R u61 Z6183 61),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,Z6860,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z6923,(R u65 Z25 65)⟩,⟨(R u76 Z791 76),Z4700,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1640,(R Z5665 u106 106),Z1640,Z1640⟩,⟨Z2454,Z6250,Z2454,Z2454⟩⟩,⟨⟨Z286,Z4079,Z7262,Z286⟩,⟨(R (R u84 Z1018 84) u116 116),Z5039,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1821 52),(R (R Z5755 u106 106) u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2680 52),Z6458,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4321,(R Z7763 u28 28),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R Z5342 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1973 u118 118),(R Z5842 u63 63),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3055 121),(R u61 Z6631 61),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4562 u106 106),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1429 84),(R Z5470 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R u61 Z6047 61),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3449,Z6782,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z6978,(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4932,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5684 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R u61 Z6299 61),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z317 7),Z4116,Z7437,(R u7 Z317 7)⟩,⟨Z1077,(R Z5237 u106 106),Z1077,Z1077⟩,⟨(R u52 Z1837 52),(R Z5774 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2848 u53 53),Z6502,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4432 u106 106),Z7845,(R Z491 u106 106)⟩,⟨(R u121 Z1265 121),(R Z5362 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),(R Z5872 u63 63),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3254,(R u61 Z6691 61),Z3254,Z3254⟩⟩,⟨⟨Z685,(R Z4595 u107 107),Z685,Z685⟩,⟨(R u93 Z1485 93),Z5593,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2248,Z6086,Z2248,Z2248⟩,⟨Z3517,Z6813,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3820,Z7046,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z4988,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1744,(R (R Z5708 u106 106) u107 107),Z1744,Z1744⟩,⟨Z2560,(R Z6362 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z334,Z4235,(R Z7593 u28 28),Z334⟩,⟨Z1119,(R (R Z5268 u106 106) u107 107),Z1119,Z1119⟩,⟨(R Z1893 u45 45),(R Z5796 u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2868,(R Z6542 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z579 76),(R Z4474 u106 106),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1328,(R Z5385 u107 107),Z1328,Z1328⟩,⟨Z2050,(R u61 Z5943 61),Z2050,Z2050⟩,⟨Z3333,Z6730,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),(R Z4630 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R Z5618 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2336,(R u61 Z6139 61),Z2336,Z2336⟩,⟨Z3566,(R Z6844 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z7154,Z194⟩,⟨(R u84 Z945 84),(R Z5014 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,(R (R Z5731 u45 45) u63 63),Z1787,Z1787⟩,⟨Z2657,(R u61 (R Z6411 u28 28) 61),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),(R Z4278 u107 107),Z7723,(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5292,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,(R Z5820 u45 45),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R u61 Z6587 61),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4511 u63 63),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1379,Z5406,Z1379,Z1379⟩,⟨Z2072,Z6002,Z2072,Z2072⟩,⟨Z3385,Z6755,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),Z4667,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1590 93),Z5640,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2408,(R u61 Z6191 61),Z2408,Z2408⟩,⟨Z3618,Z6866,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z6878,(R u1 Z13 1)⟩,⟨Z768,Z4674,Z768,Z768⟩,⟨Z1597,(R Z5646 u63 63),Z1597,Z1597⟩,⟨Z2431,(R u61 Z6203 61),Z2431,Z2431⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3935 u106 106),Z7185,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),(R Z5022 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1794,Z5738,Z1794,Z1794⟩,⟨(R Z2662 u116 116),Z6426,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z386,Z4290,(R Z7738 u28 28),Z386⟩,⟨(R u71 Z1169 71),(R Z5302 u63 63),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5826 u45 45),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6606,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4523 u45 45),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1391,Z5415,Z1391,Z1391⟩,⟨Z2077,(R u61 Z6015 61),Z2077,Z2077⟩,⟨Z3415,Z6760,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z6931,(R u65 Z30 65)⟩,⟨Z798,(R Z4707 u63 63),Z798,Z798⟩,⟨(R Z1655 u128 128),(R (R Z5671 u63 63) u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6262,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z291,(R Z4091 u45 45),Z7275,Z291⟩,⟨Z1023,Z5045,Z1023,Z1023⟩,⟨(R u52 Z1826 52),(R (R Z5761 u45 45) u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6474,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨Z450,(R Z4338 u45 45),Z7798,Z450⟩,⟨(R u84 Z1215 84),Z5350,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1981 7),(R Z5851 u63 63),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6650,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z654,(R Z4571 u106 106),Z654,Z654⟩,⟨(R u84 Z1435 84),(R Z5486 u45 45),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2196,(R u61 Z6059 61),Z2196,Z2196⟩,⟨Z3458,Z6787,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R Z6996 u28 28),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4946,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R Z5692 u63 63),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u128 128),(R u61 (R Z6311 u28 28) 61),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4202,(R Z7449 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5250 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1849,(R Z5781 u106 106),Z1849,Z1849⟩,⟨(R u117 Z2855 117),(R u61 Z6511 61),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z518 u12 12),Z4447,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),Z5371,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),(R u61 Z5899 61),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6716,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z692,(R Z4603 u107 107),Z692,Z692⟩,⟨(R (R u93 Z1497 93) u125 125),Z5606,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2259,Z6110,Z2259,Z2259⟩,⟨Z3530,Z6823,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,Z7100,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),Z4995,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1759 u106 106),(R Z5715 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2611 u118 118),Z6378,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4251 u63 63),Z7614,(R u7 Z339 7)⟩,⟨(R Z1128 u118 118),(R (R Z5276 u63 63) u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1902,(R Z5802 u107 107),Z1902,Z1902⟩,⟨(R u52 Z2885 52),(R Z6554 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z585 76),Z4486,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1340,(R Z5392 u45 45),Z1340,Z1340⟩,⟨Z2057,Z5966,Z2057,Z2057⟩,⟨Z3352,Z6740,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4643 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u29 29),(R (R Z5624 u63 63) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2346 u125 125),(R u61 Z6155 61),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3574,Z6851,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z6901,(R u1 Z18 1)⟩,⟨Z782,Z4684,Z782,Z782⟩,⟨Z1614,(R Z5653 u106 106),Z1614,Z1614⟩,⟨Z2443,Z6218,Z2443,Z2443⟩⟩,⟨⟨Z247,Z4055,Z7244,Z247⟩,⟨(R u84 Z1002 84),(R Z5027 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1814,Z5744,Z1814,Z1814⟩,⟨(R u52 Z2668 52),(R u61 Z6435 61),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u1 Z398 1),Z4302,(R Z7744 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5310,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1955,(R (R Z5831 u45 45) u63 63),Z1955,Z1955⟩,⟨(R (R u121 Z2964 121) u125 125),Z6614,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u93 Z628 93),Z4535,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1422 84),Z5440,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2081,(R u61 Z6031 61),Z2081,Z2081⟩,⟨Z3427,(R Z6769 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z6942,(R u65 Z34 65)⟩,⟨(R u76 Z802 76),Z4724,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1659,(R Z5675 u107 107),Z1659,Z1659⟩,⟨Z2481,(R u61 Z6275 61),Z2481,Z2481⟩⟩,⟨⟨Z295,Z4100,Z7303,Z295⟩,⟨(R u117 Z1053 117),(R Z5050 u63 63),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u52 Z1830 52),(R (R Z5766 u45 45) u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u117 Z2764 117),Z6482,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z462 u12 12),Z4358,Z7819,(R Z462 u12 12)⟩,⟨Z1222,(R Z5354 u107 107),Z1222,Z1222⟩,⟨(R u7 Z1990 7),(R Z5856 u63 63),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u128 128),(R u61 Z6663 61),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4583 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1439 76),Z5506,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2212 u41 41) u59 59),Z6070,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3472,Z6800,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,Z7017,(R u65 Z67 65)⟩,⟨Z881,(R Z4951 u63 63),Z881,Z881⟩,⟨Z1723,(R Z5697 u63 63),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R u61 Z6323 61),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4211,Z7508,(R u71 Z327 71)⟩,⟨Z1104,(R Z5258 u106 106),Z1104,Z1104⟩,⟨Z1862,(R (R Z5788 u63 63) u106 106),Z1862,Z1862⟩,⟨Z2859,(R u61 Z6519 61),Z2859,Z2859⟩⟩,⟨⟨Z531,Z4462,Z531,Z531⟩,⟨Z1288,(R Z5376 u106 106),Z1288,Z1288⟩,⟨Z2030,(R u61 (R Z5915 u28 28) 61),Z2030,Z2030⟩,⟨Z3317,Z6722,Z3317,Z3317⟩⟩,⟨⟨Z701,(R Z4615 u107 107),Z701,Z701⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5610 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u76 Z2288 76),Z6122,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3545,Z6833,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3859,(R Z7132 u28 28),(R Z163 u12 12)⟩,⟨Z928,(R Z5001 u63 63),Z928,Z928⟩,⟨(R Z1763 u106 106),(R Z5720 u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2620 52),(R u61 Z6387 61),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4266,Z7668,(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R Z5283 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1911 117),(R Z5808 u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2914,(R Z6566 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z589 76),Z4495,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5397,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2062,Z5978,Z2062,Z2062⟩,⟨Z3359,Z6744,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),Z4650,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1582 93),(R Z5630 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2384 126),Z6174,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,Z6857,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,Z6919,(R u65 Z22 65)⟩,⟨Z787,(R Z4692 u63 63),Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5662 u63 63),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,Z6234,Z2451,Z2451⟩⟩,⟨⟨Z269,Z4070,(R Z7253 u28 28),Z269⟩,⟨(R u84 Z1010 84),(R Z5033 u45 45),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,(R Z5752 u63 63),Z1818,Z1818⟩,⟨(R u52 Z2674 52),Z6450,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4308,(R Z7753 u28 28),(R u65 Z422 65)⟩,⟨Z1197,Z5321,Z1197,Z1197⟩,⟨Z1965,Z5838,Z1965,Z1965⟩,⟨(R u121 Z3045 121),Z6626,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4556 u106 106) u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u76 Z1426 76),(R Z5453 u63 63),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6042,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3443,Z6776,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z6967,(R u1 Z38 1)⟩,⟨Z811,(R Z4731 u63 63),Z811,Z811⟩,⟨(R u65 Z1689 65),(R Z5680 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2487,(R u61 Z6291 61),Z2487,Z2487⟩⟩,⟨⟨(R u7 Z304 7),Z4111,Z7379,(R u7 Z304 7)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z5197,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R u52 Z1834 52),(R Z5771 u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R u61 (R Z6495 u28 28) 61),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z478 76),Z4422,Z7827,(R u76 Z478 76)⟩,⟨(R u84 Z1226 84),Z5358,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),Z6686,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z680,(R (R Z4590 u45 45) u107 107),Z680,Z680⟩,⟨(R u93 Z1478 93),(R Z5590 u45 45),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2244,Z6078,Z2244,Z2244⟩,⟨Z3501,Z6810,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,Z7031,(R u65 Z71 65)⟩,⟨(R u84 Z892 84),Z4979,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1735,Z5705,Z1735,Z1735⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4223 u45 45),(R Z7588 u28 28),(R u71 Z331 71)⟩,⟨Z1113,Z5265,Z1113,Z1113⟩,⟨(R Z1869 u116 116),(R (R Z5793 u45 45) u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u117 Z2864 117),(R u61 (R Z6535 u28 28) 61),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4467 u63 63),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5381 u63 63) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2042,(R u61 Z5931 61),Z2042,Z2042⟩,⟨Z3322,Z6726,Z3322,Z3322⟩⟩,⟨⟨Z705,(R Z4623 u45 45),Z705,Z705⟩,⟨(R u126 Z1541 126),(R Z5615 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,(R u61 (R Z6131 u28 28) 61),Z2330,Z2330⟩,⟨Z3550,(R Z6841 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3864,Z7148,(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z940 u20 20),Z5010,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1770,(R Z5726 u45 45),Z1770,Z1770⟩,⟨Z2652,Z6402,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z4272,Z7701,(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5289 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,(R (R Z5815 u63 63) u107 107),Z1925,Z1925⟩,⟨(R (R Z2929 u116 116) u128 128),(R u61 Z6579 61),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z593 76),Z4508,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1373,(R Z5402 u63 63),Z1373,Z1373⟩,⟨Z2069,(R u61 (R Z5991 u28 28) 61),Z2069,Z2069⟩,⟨Z3378,Z6751,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),Z4655,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1586,Z5636,Z1586,Z1586⟩,⟨(R Z2396 u106 106),Z6186,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3614,Z6863,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z6924,(R u65 Z26 65)⟩,⟨Z794,Z4702,Z794,Z794⟩,⟨Z1643,(R Z5666 u106 106),Z1643,Z1643⟩,⟨Z2461,(R u61 Z6251 61),Z2461,Z2461⟩⟩,⟨⟨Z287,(R Z4082 u106 106),Z7265,Z287⟩,⟨(R (R u84 Z1019 84) u116 116),Z5040,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1822,(R (R Z5756 u106 106) u107 107),Z1822,Z1822⟩,⟨(R u52 Z2683 52),Z6462,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4326,(R Z7767 u28 28),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z5344 u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1974 u118 118),Z5844,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3057 121),Z6634,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4564 u106 106),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u76 Z1430 76),(R Z5471 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6050,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3452,(R Z6783 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,Z6988,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),Z4934,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5685 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z6302,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z318 71),(R Z4118 u63 63),Z7439,(R u71 Z318 71)⟩,⟨Z1079,Z5242,Z1079,Z1079⟩,⟨(R u52 Z1838 52),(R Z5776 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2849 u53 53) u63 63),(R u61 Z6503 61),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z493,(R Z4434 u107 107),Z493,Z493⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5365 u45 45),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u71 Z2012 71),(R u61 Z5875 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3255,Z6698,Z3255,Z3255⟩⟩,⟨⟨Z686,(R Z4596 u107 107),Z686,Z686⟩,⟨(R u93 Z1487 93),Z5595,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2250,(R u61 Z6087 61),Z2250,Z2250⟩,⟨Z3519,Z6814,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3821,Z7061,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z4989,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1750,(R Z5710 u106 106),Z1750,Z1750⟩,⟨(R u52 Z2576 52),Z6366,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4243,(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨(R Z1124 u118 118),(R Z5270 u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1896 u45 45) u53 53),(R Z5797 u107 107),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z2869,(R u61 (R Z6543 u28 28) 61),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z581 76),(R Z4478 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1336,(R Z5387 u107 107),Z1336,Z1336⟩,⟨Z2052,Z5954,Z2052,Z2052⟩,⟨Z3335,Z6731,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R Z4631 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z5619 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z6142,Z2339,Z2339⟩,⟨Z3568,(R Z6845 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,Z7155,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z5015 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,Z5733,Z1788,Z1788⟩,⟨Z2658,Z6414,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),(R Z4279 u107 107),Z7729,(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5293,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5821 u45 45),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6590,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4512 u63 63),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1384,(R Z5407 u63 63),Z1384,Z1384⟩,⟨Z2073,(R u61 Z6003 61),Z2073,Z2073⟩,⟨Z3386,Z6756,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z4668,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1591 93),Z5641,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2426 u63 63),(R Z6194 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3619,Z6870,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35246 ok35246)
