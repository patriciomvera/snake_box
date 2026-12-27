import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39464 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 891789696731185164) (lf 57349)) (node (lf 14966579355) (lf 963880277192015883) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705567) (lf 819749694074175532) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 1035933474257322048) (lf 6510223393) (lf 6510223393))) (node (node (lf 9740205138888510980100) (lf 3391845) (lf 8191291198819703324692) (lf 9740205138888510980100)) (node (lf 1368103) (lf 702645109854011416) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 9150404814656219037748) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712081637) (lf 123153758814284) (lf 16712081637) (lf 16712081637))) (node (node (lf 1204243) (lf 900803493189845003) (lf 101166075904032) (lf 1204243)) (node (lf 8707709974640019669132) (lf 83571340050456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 135255098540210) (lf 7231754255613330292744) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7896026202252887867526) (lf 900818886352863239) (lf 8191210146121038413866) (lf 7896026202252887867526)) (node (lf 846777897163571348) (lf 1080949679992553500) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16577716439) (lf 1026930672914726970) (lf 16577716439) (lf 16577716439)) (node (lf 3293449) (lf 828759097586614280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3408193) (lf 999900281742016524) (lf 1335429)) (node (lf 87046201075363972919820312) (lf 131950455947340) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115691421881) (lf 1026915279751823404) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859779) (lf 1116998269160849472) (lf 1859779) (lf 1859779))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 6272631657866327261206) (lf 80999653353768227677749252)) (node (lf 12416589991) (lf 8412490000317058220056) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 8855301945472603127860) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757540335786) (lf 8412724221582542372950) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14161207443) (lf 810733704162213916) (lf 108863999754272) (lf 14161207443)) (node (lf 62126769446929) (lf 9150620972045170425880) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 8412616117599299239990) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 8191020976244990836744) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 864791193341919286) (lf 936853188446388286) (lf 12416393365)) (node (lf 105015642841239) (lf 8265042150715703230492) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711868617) (lf 1080981565829988410) (lf 16711868617) (lf 16711868617)) (node (lf 3227925) (lf 7674701293364533772296) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 747678904554356756) (lf 2483101701)) (node (lf 11476983971) (lf 125353654517850) (lf 11476983971) (lf 11476983971)) (node (lf 5570601027) (lf 8265042159511796252716) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365639) (lf 1008916274136957000) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187975) (lf 3506553) (lf 7674638250666331865110) (lf 1187975)) (node (lf 828759099600830600) (lf 900803493190123544) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 1080962874132234292) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 1117018059967332442) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 1026906486007955484) (lf 7305658340891777351716) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 9150359765465805717532) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008921229322158224) (lf 1008906378532306998) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17181802684) (lf 828747002958528520) (lf 17181802684) (lf 17181802684))) (node (node (lf 1286173) (lf 5100748811) (lf 1071978769453793374) (lf 1286173)) (node (lf 106115288719513) (lf 8412679153700431380508) (lf 106115288719513) (lf 106115288719513)) (node (lf 794715) (lf 1080990361923141690) (lf 794715) (lf 794715)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 7231916391796985692180) (lf 13221666949)) (node (lf 11611185315) (lf 1117015860944044043) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 1080958476085837868) (lf 55530505183301) (lf 55530505183301)) (node (lf 15503777959) (lf 1008923970718318668) (lf 15503777959) (lf 15503777959))) (node (node (lf 2214731789) (lf 109960223064075) (lf 8781532967083465801750) (lf 2214731789)) (node (lf 1351104630041640972) (lf 9150449835259330035736) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 8855446060660679245876) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952529) (lf 1035953267077333092) (lf 17248952529) (lf 17248952529))) (node (node (lf 47830836387863) (lf 900814488306286599) (lf 891813892429758502) (lf 47830836387863)) (node (lf 819754100241744018) (lf 7896026204447548293148) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1728661) (lf 1080963974583681078) (lf 1728661) (lf 1728661)) (node (lf 3219847) (lf 6272631650169745866760) (lf 3219847) (lf 3219847))) (node (node (lf 103364630364300) (lf 105562176585792) (lf 103364630364300) (lf 103364630364300)) (node (lf 1414162721943142426) (lf 8486529180390187106332) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418639) (lf 105559156686912) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 6493929530858903093260) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3506487) (lf 7674584201973245181964) (lf 548869)) (node (lf 999903581552459926) (lf 1035937874518523976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691372703) (lf 8264961094718503436332) (lf 106115691372703) (lf 106115691372703)) (node (lf 17248821457) (lf 8412724209487914467392) (lf 17248821457) (lf 17248821457))) (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7010456384819777716246) (lf 7379382255801213173892)) (node (lf 1324114369164140550) (lf 8412417942723020161048) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 98531217821735768226848774) (lf 98962086772788) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040049) (lf 125352782102604) (lf 2040049) (lf 2040049))) (node (node (lf 5570207763) (lf 83571944144920) (lf 101166210138144) (lf 5570207763)) (node (lf 12819243183) (lf 963853891597418520) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 7896071254737473241142) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 5534689829625983565832) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 98965375254580) (lf 936849889374634032) (lf 18143619768341)) (node (lf 1499191) (lf 864776895462899740) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 109959619084346) (lf 16577650839) (lf 16577650839)) (node (lf 3244301) (lf 7674638242969750470664) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3547567) (lf 8191246158425383026700) (lf 1335431)) (node (lf 1335331) (lf 136347495530507) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 94566456180780) (lf 141300197744817) (lf 141300197744817)) (node (lf 195719848542276) (lf 1026930672914759752) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 95118293049477) (lf 3506545) (lf 8191093041535610290198) (lf 95118293049477)) (node (lf 1515687) (lf 810731500911099928) (lf 1515687) (lf 1515687)) (node (lf 12101424440460528091144) (lf 7896107282434980642868) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1941677) (lf 8486529212276024311894) (lf 1941677) (lf 1941677))) (node (node (lf 1220629) (lf 85770967138332) (lf 130854232637472) (lf 1220629)) (node (lf 11879702701) (lf 1116976278928293912) (lf 11879702701) (lf 11879702701)) (node (lf 62127843385361) (lf 900819989488533558) (lf 62127843385361) (lf 62127843385361)) (node (lf 25233924214) (lf 6051207670890045292552) (lf 25233924214) (lf 25233924214))) (node (node (lf 32437539397651) (lf 1008906378532012039) (lf 909834889216999492) (lf 32437539397651)) (node (lf 135802505322647) (lf 9150485866255372320796) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843353) (lf 125351037190202) (lf 1843353) (lf 1843353)) (node (lf 3211543) (lf 8191237149027105013768) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3539273) (lf 891794094777696276) (lf 4630618117)) (node (lf 15235113123) (lf 136348502523994) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 963864884029259820) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 109959619231816) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302667) (lf 3416479) (lf 909828289865531414) (lf 1302667)) (node (lf 1342096881098178570) (lf 1026904284635545624) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 13490495625) (lf 8265105214304626065460) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317645164718) (lf 1117024657037197402) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190661) (lf 1035913685531148316) (lf 936849888569327652) (lf 99516071190661)) (node (lf 3557187619) (lf 7379508363183486566428) (lf 3557187619) (lf 3557187619)) (node (lf 1080987069898621072) (lf 100064014581814) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1720444884563509310) (lf 8191047997842755108872) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15944730714125) (lf 123151745236999) (lf 8191246185913173721150) (lf 15944730714125)) (node (lf 12953526453) (lf 963856090620674076) (lf 12953526453) (lf 12953526453)) (node (lf 794653) (lf 131949851967546) (lf 794653) (lf 794653)) (node (lf 3195173) (lf 828743704692031500) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3178845) (lf 891813891221798932) (lf 188423)) (node (lf 125905692565667) (lf 1117019160485757030) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495683) (lf 9150611975841031946284) (lf 13490495683) (lf 13490495683)) (node (lf 135805726941383) (lf 1117010363385823308) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 131950455947275) (lf 855768595756744730) (lf 3288473609)) (node (lf 103915460059301) (lf 8265042148516679974936) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448781) (lf 1035926878798266420) (lf 5436448781) (lf 5436448781)) (node (lf 974947) (lf 9150666050922397696102) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 1008900880973791239) (lf 1071957877524906022) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 8486322014807327686684) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761367) (lf 963875879145439290) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 7305649318299359805448) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 1035933474257108999) (lf 2214846491) (lf 2214846491)) (node (lf 12953559197) (lf 9150666010240467468316) (lf 12953559197) (lf 12953559197)) (node (lf 105785658223678075989245982) (lf 1080969471202000960) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440941) (lf 7305586270103599759372) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 828755799320117260) (lf 548875)) (node (lf 53328528777241) (lf 117656804573260) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565935485086) (lf 9150404810258172526636) (lf 105565935485086) (lf 105565935485086)) (node (lf 6778806339) (lf 8486529200181396406336) (lf 6778806339) (lf 6778806339))) (node (node (lf 352267) (lf 3457383) (lf 792716001010778134) (lf 352267)) (node (lf 15503515811) (lf 702645113209454616) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 1080962874132086836) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040960227) (lf 131949851967564) (lf 16040960227) (lf 16040960227))) (node (node (lf 3422773267) (lf 1026904286984699928) (lf 936839987327189024) (lf 3422773267)) (node (lf 16040452267) (lf 8412724187497681911832) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 8486367065097252634678) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 6124985639985762959368) (lf 8523800631) (lf 8523800631))) (node (node (lf 1261025489527685140) (lf 1008905279020367883) (lf 7305793455477668479024) (lf 1261025489527685140)) (node (lf 11437512784544503578662) (lf 8412580074508629049372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 125351037075514) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 882806691161735176) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7231799298206673846292) (lf 1597579)) (node (lf 6644080675) (lf 1026938372113596502) (lf 6644080675) (lf 6644080675)) (node (lf 9445602264933595545776) (lf 8265006130714777223212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789637) (lf 109959619117128) (lf 15369789637) (lf 15369789637))) (node (node (lf 774704907479523466) (lf 3424627) (lf 7305658333195195957270) (lf 774704907479523466)) (node (lf 1450149) (lf 7084369463003828371480) (lf 1450149) (lf 1450149)) (node (lf 13490512069) (lf 8486403092794760036404) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1080981566769725526) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029701) (lf 85771235721244) (lf 936856480001851424) (lf 29138736029701)) (node (lf 12953460909) (lf 7084324429206577840156) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298454544) (lf 1026920777310109750) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040055) (lf 828744803935240200) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 1035927976698888203) (lf 909835988728627270) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 1008892084881031196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950537) (lf 8456454202) (lf 16711950537) (lf 16711950537)) (node (lf 3424537) (lf 8781541966586139164680) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 55528357404707) (lf 1026943867054456839) (lf 55528357404707) (lf 55528357404707)) (node (lf 13624729795) (lf 1116987273641558060) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 8855464086054305038408) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433735) (lf 3441023) (lf 7231979443291280621590) (lf 1433735)) (node (lf 783720904639398026) (lf 83571339903000) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646729) (lf 963869284760207412) (lf 1646729) (lf 1646729)) (node (lf 202317723713584) (lf 8855464099248444571744) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10537312389) (lf 1116978478823964700) (lf 7674737337554715590692) (lf 10537312389)) (node (lf 3691405331) (lf 8412526031313100505116) (lf 3691405331) (lf 3691405331)) (node (lf 5839151123) (lf 9150593966940080570422) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 792708304429383688) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214830093) (lf 125351036928007) (lf 8191291226307494019142) (lf 2214830093)) (node (lf 16711622837) (lf 1080949679992815644) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 900825484630753344) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 7453151215494289850380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3211615) (lf 7674701299961603538964) (lf 1237127)) (node (lf 15369347237) (lf 1117024658043895920) (lf 15369347237) (lf 15369347237)) (node (lf 15369543813) (lf 9150666019036560490540) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 126450683035724) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 702645114081869848) (lf 828753601236353050) (lf 5436219409)) (node (lf 103915728511117) (lf 900803496814116888) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 900819985864540214) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 5460866824533992112136) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 1116987274648551468) (lf 8191237165519779430438) (lf 100615582834835)) (node (lf 101716973740181) (lf 864776894657544220) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 1035933474257109050) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 828753600028393480) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 1080969471201902603) (lf 2080595991) (lf 2080595991)) (node (lf 864795044384964764) (lf 7084360466799689891884) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123160269340830) (lf 8265105220901695832128) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244337) (lf 828747003226963980) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 882806691430170636) (lf 77978150488493595035746308)) (node (lf 53328528744465) (lf 123151745384459) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356162593) (lf 94563100737580) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 9150620994035402981440) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3285391) (lf 891795194289324054) (lf 1400971)) (node (lf 8486322024707295297670) (lf 7379472332187444281368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 864790089602433076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16040681643) (lf 1035945568885227606) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013707411) (lf 1116976279532273688) (lf 882802288551657504) (lf 12013707411)) (node (lf 1450033) (lf 1008889887871205400) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 900819986133090358) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130791) (lf 7231790284410349322248) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893333) (lf 1080962875676033076) (lf 8191246178216592326704) (lf 10268893333)) (node (lf 105015777091735) (lf 864776898818342940) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040023) (lf 8456339514) (lf 2040023) (lf 2040023)) (node (lf 3293455) (lf 999900281473581064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 828747003763834900) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 117656804900950) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620096901296) (lf 864785694911365164) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676901) (lf 8486466154184659615816) (lf 15906676901) (lf 15906676901))) (node (node (lf 647179) (lf 3408249) (lf 7010528442413815775254) (lf 647179)) (node (lf 12416589961) (lf 8855256894083166552088) (lf 12416589961) (lf 12416589961)) (node (lf 1646791) (lf 98962086920244) (lf 1646791) (lf 1646791)) (node (lf 1648379043718676558) (lf 1080987063388209242) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 10182836931262867980292) (lf 1008892084880637959) (lf 999907975236206624) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 774704903854850076) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 100064014467126) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039993) (lf 7674521149379438624776) (lf 2039993) (lf 2039993))) (node (node (lf 711654513434574986) (lf 100064887291958) (lf 936859785516154954) (lf 711654513434574986)) (node (lf 106115288719541) (lf 1116978477548535836) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376087579) (lf 1035953265466703930) (lf 6376087579) (lf 6376087579)) (node (lf 3244315) (lf 8781650052977196253192) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 7674593213570546450452) (lf 10000375941)) (node (lf 55528357404677) (lf 1035951066443415563) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235375299) (lf 8412679162496524402732) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 9150666034429723279432) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695919) (lf 83571943604235) (lf 8191210135125922136086) (lf 1695919)) (node (lf 24741897609229) (lf 8265006119719660945432) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 1080962874132348980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194321) (lf 9150666047623862812768) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 819749693805658119) (lf 7010555472807673069606) (lf 1237015)) (node (lf 12148170915) (lf 819740897981153308) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 8855473083357955145782) (lf 1728659) (lf 1728659)) (node (lf 1157561459784024256) (lf 891787497707929608) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 103914386186381) (lf 9060728890) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 8486511165991677591580) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 8855337980866691924032) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 675616912067182604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 7453376399873705295892) (lf 40133852209157)) (node (lf 125906229502117) (lf 6346382606463792283672) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359235) (lf 819754093328646196) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712081639) (lf 1026943867054456908) (lf 16712081639) (lf 16712081639))) (node (node (lf 11879456905) (lf 83571943882776) (lf 909828290133966874) (lf 11879456905)) (node (lf 6936768500368374268044) (lf 1026904284635693080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 1008906378532044854) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603))) (node (node (lf 118209782145171) (lf 98965106671668) (lf 891813892698193962) (lf 118209782145171)) (node (lf 103916265447573) (lf 85767947239452) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038163) (lf 109956263641146) (lf 14967038163) (lf 14967038163)) (node (lf 3178761) (lf 8191102041038283653128) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 105562445430848) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956091) (lf 8412526040109193527340) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 9150548936441364922432) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 747674506507845644) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 909804095509102604) (lf 90117)) (node (lf 12819095703) (lf 109960223211592) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893935570974) (lf 7084369473998944649260) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1585320401457250336) (lf 1080969471202115648) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 9740205143287027277830) (lf 3424613) (lf 8781587009179482718228) (lf 9740205143287027277830)) (node (lf 56628540137507) (lf 7895909108658213191704) (lf 56628540137507) (lf 56628540137507)) (node (lf 98530627489893313900199942) (lf 864790088797077556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974501) (lf 1035953265466703948) (lf 1974501) (lf 1974501))) (node (node (lf 1543675923) (lf 900803497686532120) (lf 891802890870751264) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 963853889181499416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 100064014319670) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7305541231908302716936) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 900818890580885556) (lf 855785096081817648) (lf 7896026205551489900678)) (node (lf 828761849185206420) (lf 1116978477548388380) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038103) (lf 1035937872303685690) (lf 14967038103) (lf 14967038103)) (node (lf 3326217) (lf 7010555456314998652936) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3440961) (lf 1071957875780075532) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 131950724382796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421873) (lf 1035922479140782124) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859747) (lf 963880277192048712) (lf 1859747) (lf 1859747))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 6493992586751244533782) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 8855211858086892765208) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 9150449850652492824628) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857051963562) (lf 8486511197877514797142) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013756563) (lf 819740897712504839) (lf 111063023042592) (lf 12013756563)) (node (lf 1369129474381414416) (lf 1035911485635477528) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 62128917192781) (lf 8486403093894271664182) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 8781316786604770230280) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393353) (lf 900819990092513334) (lf 999903583229689918) (lf 12416393353)) (node (lf 100617327796375) (lf 8412616103305648078876) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430052505) (lf 1117010363385823290) (lf 14430052505) (lf 14430052505)) (node (lf 3277077) (lf 8191210127429340741640) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 101165002129428) (lf 4630585349)) (node (lf 12013854883) (lf 126452897726554) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 8412616112101741101100) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 1026930672914874440) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302673) (lf 3539321) (lf 855785094336987158) (lf 1302673)) (node (lf 1400875) (lf 83567984459800) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1116991671688069172) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194287) (lf 125352782102618) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657349) (lf 1026906486276390940) (lf 855785095276511268) (lf 86321931657349)) (node (lf 1466419) (lf 774704906270769180) (lf 1466419) (lf 1466419)) (node (lf 1080978823360086160) (lf 1026920777310224438) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 69826438225983) (lf 7231817306008113594376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 117656804573242) (lf 7305793463174249873470) (lf 18143888236565)) (node (lf 136902151184567) (lf 8486466129995403804700) (lf 136902151184567) (lf 136902151184567)) (node (lf 745549) (lf 1117019159478976570) (lf 745549) (lf 745549)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 7674638249566820237332) (lf 13221798021)) (node (lf 12148056227) (lf 123154363039840) (lf 12148056227) (lf 12148056227)) (node (lf 55530236715013) (lf 1116987273641672748) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143526599) (lf 1026938369496236108) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 117656804573195) (lf 7674737329858134196246) (lf 3288473613)) (node (lf 97318390292645) (lf 864774699795087384) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1008905281033994292) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174948529) (lf 9150666049822886068324) (lf 16174948529) (lf 16174948529))) (node (node (lf 47832447000599) (lf 94567060308012) (lf 909828290939273254) (lf 47832447000599)) (node (lf 1482805) (lf 819740900128636956) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 1116992771602710582) (lf 14161584277) (lf 14161584277)) (node (lf 3227907) (lf 6493992579054663139336) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 963875882433953856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11584834533905444192282) (lf 8855464061865049227292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364418591) (lf 1008911876090331200) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 828744804203675660) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548871) (lf 3522871) (lf 828753600296828940) (lf 548871)) (node (lf 35736342749209) (lf 1080973870792310856) (lf 35736342749209) (lf 35736342749209)) (node (lf 864796144030826654) (lf 8412535047308448284716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668560) (lf 8486511185782886891584) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1138699) (lf 3359079) (lf 7674539171474529533974) (lf 1138699)) (node (lf 10847144912192639614982) (lf 8486204919017992585240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768159698950) (lf 1008905279020417076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974473) (lf 1117019159478976588) (lf 1974473) (lf 1974473))) (node (node (lf 1812127763) (lf 83572212580376) (lf 855775192826560544) (lf 1812127763)) (node (lf 16040468655) (lf 1008889885857890328) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 864791190053584950) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 5682263782215928414216) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 963869285364187188) (lf 999900284157935664) (lf 13745439023113)) (node (lf 30239992635415) (lf 7896071240443822080028) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 117653516156986) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 8191147077034557440008) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3178821) (lf 8191291194421656813580) (lf 1597575)) (node (lf 2617548835) (lf 9060728908) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171377) (lf 7379562415175108132908) (lf 106115557171377) (lf 106115557171377)) (node (lf 195719848542244) (lf 1035937872303718472) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 6346382602072256233604) (lf 3539313) (lf 828753600967917590) (lf 6346382602072256233604)) (node (lf 1368201) (lf 810731501850624024) (lf 1368201) (lf 1368201)) (node (lf 1477220814650114056) (lf 900818887560986676) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175177957) (lf 8855464093750886432854) (lf 16175177957) (lf 16175177957))) (node (node (lf 29138736029715) (lf 864776894657298439) (lf 891817184522125344) (lf 29138736029715)) (node (lf 106114751783085) (lf 6641602571436743295004) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 963870381587398710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 6124994647185017716744) (lf 25233924214) (lf 25233924214))) (node (node (lf 50031738724379) (lf 1008906381149601846) (lf 936856486981271620) (lf 50031738724379)) (node (lf 135801968320663) (lf 900805695837372444) (lf 135801968320663) (lf 135801968320663)) (node (lf 2040009) (lf 126450683035706) (lf 2040009) (lf 2040009)) (node (lf 3227927) (lf 8781532959386884407304) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 936830091722489876) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 136347495645195) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 94564040409132) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 8486511190180933402696) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433739) (lf 3359103) (lf 936849887629803542) (lf 1433739)) (node (lf 1342104577679573002) (lf 1035911484024504344) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1712329) (lf 8412679166894570913844) (lf 1712329) (lf 1712329)) (node (lf 1974385) (lf 131949851967578) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 1080949681536499740) (lf 999900283352629284) (lf 10268876933)) (node (lf 3557187603) (lf 810733699934355484) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 8412724203990356328502) (lf 1728595) (lf 1728595)) (node (lf 1720444884026638398) (lf 738665108095631368) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1946378261) (lf 123154362794042) (lf 8191291221909447508030) (lf 1946378261)) (node (lf 106115288703129) (lf 1008892084881145884) (lf 106115288703129) (lf 106115288703129)) (node (lf 630813) (lf 136347898544186) (lf 630813) (lf 630813)) (node (lf 3227941) (lf 7010429357724455305228) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3195229) (lf 936849887495585812) (lf 319495)) (node (lf 125906229436579) (lf 1117019159478976523) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369543875) (lf 1026915281496997932) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 117656200593484) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 136348502523915) (lf 882790193923620890) (lf 5435957257)) (node (lf 95119232770189) (lf 8486403077401597247512) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 9150666023434607001652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974899) (lf 1080990362862747750) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 1008900883591462956) (lf 8191210143922015158310) (lf 84023517438318590189256710)) (node (lf 1387137825643986964) (lf 8855256896282189807644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641470535) (lf 105559156588602) (lf 52232641470535) (lf 52232641470535)) (node (lf 3318163) (lf 7674584199774221926408) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 1035933476472012864) (lf 2214846487) (lf 2214846487)) (node (lf 12685058221) (lf 1080949680932519964) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 1116998268757835840) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457325) (lf 7674521151578461880332) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 828759097855049740) (lf 286739)) (node (lf 53328528777233) (lf 6040420363) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144030826654) (lf 819749698637578284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806307) (lf 9150611986836148224064) (lf 6778806307) (lf 6778806307))) (node (node (lf 614411) (lf 3162479) (lf 101165136347158) (lf 614411)) (node (lf 12282355879) (lf 6715389545532692463640) (lf 12282355879) (lf 12282355879)) (node (lf 7896134315035445444742) (lf 1116991671687921716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960203) (lf 136347898544204) (lf 16040960203) (lf 16040960203))) (node (node (lf 5570256915) (lf 1026904287253135384) (lf 999890383049900064) (lf 5570256915)) (node (lf 12819226791) (lf 8486511163792654336024) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 8855301946572114755638) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 6493920521460625080328) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261021641035644936) (lf 1026919677798285323) (lf 7674728336952530599984) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 8486367050803601473564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 126450682921018) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211535) (lf 891813890416492552) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7305586274501646270484) (lf 1335443)) (node (lf 2886000675) (lf 1035945571099918422) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620231151800) (lf 8486367059599694495788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789605) (lf 963880277460566088) (lf 15369789605) (lf 15369789605))) (node (node (lf 774704907278172292) (lf 3506547) (lf 7674593214670058078230) (lf 774704907278172292)) (node (lf 12416491657) (lf 7379517368183718068248) (lf 12416491657) (lf 12416491657)) (node (lf 13490512069) (lf 8855337974269622157364) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574823) (lf 1117010363788755030) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83417800140907063963435012) (lf 963856091224653852) (lf 999906875724562464) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 7379472334386467536924) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 1035927976699068470) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130745) (lf 7010438362724686807048) (lf 16712130745) (lf 16712130745))) (node (node (lf 85232590957989897477251082) (lf 1080963975187660854) (lf 936857586492899398) (lf 85232590957989897477251082)) (node (lf 9076626847213796245654) (lf 1026906483658948636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950489) (lf 1026943867054456890) (lf 16711950489) (lf 16711950489)) (node (lf 3490073) (lf 7674755336560062316552) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 7674584206371291693076) (lf 10000343173)) (node (lf 55528894275619) (lf 1026943869403299936) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161600707) (lf 94566456328236) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 9150611991234194735176) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695879) (lf 3473791) (lf 7305766419586253045782) (lf 1695879)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1008905279020679220) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 1026943868799320160) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147990677) (lf 85771236130844) (lf 8191246171619522560036) (lf 12147990677)) (node (lf 3959840803) (lf 8486313007608072929308) (lf 3959840803) (lf 3959840803)) (node (lf 12470404365078690807826) (lf 1008906380545622070) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952545) (lf 101164196823048) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946329101) (lf 125351036928011) (lf 1946329101) (lf 1946329101)) (node (lf 12953526425) (lf 1116978477548650524) (lf 12953526425) (lf 12953526425)) (node (lf 53332690034767) (lf 8265042170506912530496) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 7674512144379207122956) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3244383) (lf 7305793440084505690132) (lf 1368199)) (node (lf 12148056197) (lf 136347898544135) (lf 12148056197) (lf 12148056197)) (node (lf 1026930679425286276) (lf 1080958477025542188) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175128805) (lf 131948912263244) (lf 16175128805) (lf 16175128805))) (node (node (lf 9731940489) (lf 774702707851493400) (lf 828755800259641370) (lf 9731940489)) (node (lf 130304007577741) (lf 963853888912982040) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 100060658876470) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 5534653800828964536328) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118207768879251) (lf 94566456066055) (lf 7674737338654227218470) (lf 118207768879251)) (node (lf 103915996995749) (lf 900805692213379100) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104422856248672326) (lf 1080969471201902650) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3514795) (lf 7231871349203642138632) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1116998269764829248) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 7379508371979579588652) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 8412679173491640680512) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260721) (lf 7010456379322219577356) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1106053) (lf 3326271) (lf 891813890684928012) (lf 1106053)) (node (lf 53330676293657) (lf 123154631229516) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 963864884029112364) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 1035933475868033088) (lf 1892579) (lf 1892579))) (node (node (lf 1663115) (lf 3309935) (lf 909809593067241494) (lf 1663115)) (node (lf 11879637157) (lf 774702703892070424) (lf 11879637157) (lf 11879637157)) (node (lf 8486466157489704943750) (lf 7896071253637961613364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857723248842) (lf 1080981565830021206) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161191059) (lf 83571944439832) (lf 891809487940616224) (lf 14161191059)) (node (lf 35737416605713) (lf 8486529178191163850776) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412361) (lf 7896107283534492270646) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130775) (lf 7305577260705321746440) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893321) (lf 1116991672695062580) (lf 882809992917844030) (lf 10268893321)) (node (lf 135802505339063) (lf 900805692481929244) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761433) (lf 117653784674362) (lf 1761433) (lf 1761433)) (node (lf 3326223) (lf 1071957875511640072) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7010456383720266088468) (lf 1089541)) (node (lf 11476967587) (lf 123151745499143) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 900814488574951468) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 8855401035659521736776) (lf 15369543845) (lf 15369543845))) (node (node (lf 647199) (lf 3424633) (lf 7305676347593705472022) (lf 647199)) (node (lf 1515697) (lf 9150404799263056248856) (lf 1515697) (lf 1515697)) (node (lf 13490512009) (lf 1008905279020564532) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740367253582) (lf 1117015860944044122) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 10268876947) (lf 1008892087498440732) (lf 1071967769371164704) (lf 10268876947)) (node (lf 16174817457) (lf 8264916049926136627228) (lf 16174817457) (lf 16174817457)) (node (lf 132505178546321) (lf 8265105215404137693238) (lf 132505178546321) (lf 132505178546321)) (node (lf 2105581) (lf 8191029983444245594120) (lf 2105581) (lf 2105581))) (node (node (lf 86871888846986) (lf 105557411708939) (lf 1071967774337515594) (lf 86871888846986)) (node (lf 12416639157) (lf 85770363306012) (lf 12416639157) (lf 12416639157)) (node (lf 6107586587) (lf 1080989262411497530) (lf 6107586587) (lf 6107586587)) (node (lf 3277083) (lf 5534689831825006821388) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 8191102047635353419796) (lf 11074117765)) (node (lf 55528894275589) (lf 1080987064931844192) (lf 55528894275589) (lf 55528894275589)) (node (lf 8338874188302428700867) (lf 963864886713696300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 1080973870188331080) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581133446) (lf 85770966892555) (lf 7305793441184017317910) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 8412580072309605793816) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1116991671688183860) (lf 13893198019) (lf 13893198019)) (node (lf 16175194289) (lf 1080987064327864416) (lf 16175194289) (lf 16175194289))) (node (node (lf 30238247673875) (lf 819749693805658123) (lf 7305703377987562766374) (lf 30238247673875)) (node (lf 12148170899) (lf 7084369465202851627036) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 9150620988537844842550) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 909801896485847048) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 9329164346) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371814629418) (lf 8855446047466539712540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701855) (lf 9150485886046581620800) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326247) (lf 6051207673089068548108) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 7674737328758622568468) (lf 40133852274697)) (node (lf 125905692565637) (lf 6641530511643681980440) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 819754094268170292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974503) (lf 1035951066443415628) (lf 1974503) (lf 1974503))) (node (node (lf 14026940553) (lf 864774700399067160) (lf 936849887898239002) (lf 14026940553)) (node (lf 8707709976289488486564) (lf 1035911484024651800) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 1026920777309962294) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 6272523563778688778248) (lf 1859795) (lf 1859795))) (node (node (lf 118209782210711) (lf 98959939239947) (lf 936849888971980842) (lf 118209782210711)) (node (lf 101716973625493) (lf 1008892084880883740) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 963880277192015930) (lf 14430134471) (lf 14430134471)) (node (lf 3211529) (lf 6494019600652427411464) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 109960223096904) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 8855247897879028072492) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 963875881829974080) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 101164465258508) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 936825693675978764) (lf 155653)) (node (lf 14966579351) (lf 1008916276754251848) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719070832541726) (lf 7379517379178834346028) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15101321425) (lf 1116998268757950528) (lf 15101321425) (lf 15101321425))) (node (node (lf 9731907717) (lf 3457381) (lf 693636808134836246) (lf 9731907717)) (node (lf 1324087979878400006) (lf 702645110793535512) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 98531217785703672605851654) (lf 900818886352912436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040037) (lf 1080989262411497548) (lf 2040037) (lf 2040037))) (node (node (lf 1812111379) (lf 83571944030232) (lf 936838887815544864) (lf 1812111379)) (node (lf 11879702699) (lf 8265105198911463276568) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 7379562420672666271798) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 7674476113383164837896) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551422750854) (lf 98961147199495) (lf 882806693846089776) (lf 7896026205551422750854)) (node (lf 846776247694688404) (lf 85770363158556) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16577650887) (lf 1080973869248479290) (lf 16577650887) (lf 16577650887)) (node (lf 3178765) (lf 7231916385199915925512) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3473729) (lf 7305766414088694906892) (lf 1138823)) (node (lf 87046201075363972919787536) (lf 136347495530503) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 1080958476085575724) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 109957203198024) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 828752501456273430) (lf 81000834017446539126980612)) (node (lf 1450151) (lf 9150359763266782461976) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 864790092957876276) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974509) (lf 8855446079352376918102) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 819740903148535836) (lf 114361557975072) (lf 14161240211)) (node (lf 1369155862660481040) (lf 9150666008041444212760) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 62128917192777) (lf 8855337975369133785142) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 5682272789415183171592) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 828746454143238280) (lf 100064618446902) (lf 1071961177267748926) (lf 828746454143238280)) (node (lf 105015642742935) (lf 8486403079600620503068) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843401) (lf 117656200593466) (lf 1843401) (lf 1843401)) (node (lf 3293461) (lf 7305793433487435923464) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 855765297221861396) (lf 1409392645)) (node (lf 15235080355) (lf 131950455947354) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 8486403088396713525292) (lf 5570617411) (lf 5570617411)) (node (lf 56631493189671) (lf 1080973869248626760) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433745) (lf 3187075) (lf 882806692101259286) (lf 1433745)) (node (lf 32438613270563) (lf 963853888912834584) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646789) (lf 98964502839348) (lf 1646789) (lf 1646789)) (node (lf 16040911055) (lf 1117019159478976602) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339658901) (lf 1035913685262712860) (lf 882806693040783396) (lf 99516339658901)) (node (lf 3691421747) (lf 810733698726395932) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670224) (lf 1035927976699183158) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563640414) (lf 7305604282303086018568) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236557) (lf 6040272907) (lf 7674728344649111994430) (lf 18143888236557)) (node (lf 12416639129) (lf 8855401011470265925660) (lf 12416639129) (lf 12416639129)) (node (lf 745501) (lf 126452293746746) (lf 745501) (lf 745501)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3408215) (lf 855785094202769428) (lf 1105927)) (node (lf 15369281699) (lf 1117018060974129252) (lf 15369281699) (lf 15369281699)) (node (lf 11953832472922519257092) (lf 94566456442924) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143526567) (lf 1035945568885194828) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 123154362793995) (lf 8191246163922941165590) (lf 5435957261)) (node (lf 103915728511147) (lf 900803493458673688) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436448837) (lf 8486529193584326639668) (lf 5436448837) (lf 5436448837)) (node (lf 141303419117745) (lf 1080989263351119972) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47832446984211) (lf 963864887317676076) (lf 936849888703545382) (lf 47832446984211)) (node (lf 29140480991253) (lf 8264961085922410414108) (lf 29140480991253) (lf 29140480991253)) (node (lf 1613973) (lf 900825483422728250) (lf 1613973) (lf 1613973)) (node (lf 3252619) (lf 7010501413119470108680) (lf 3252619) (lf 3252619))) (node (node (lf 103364630315148) (lf 105562176700480) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953559221) (lf 1026906485403975708) (lf 12953559221) (lf 12953559221)) (node (lf 105784551419033653416149022) (lf 1026926274868248640) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7010438364923710062604) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 7305658327697637818380) (lf 155659)) (node (lf 18143888220177) (lf 1117002667811340360) (lf 18143888220177) (lf 18143888220177)) (node (lf 105565935550638) (lf 8486322023603420708908) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859683) (lf 9150593972437638709312) (lf 1859683) (lf 1859683))) (node (node (lf 106507) (lf 3408231) (lf 738672804677025814) (lf 106507)) (node (lf 11745419427) (lf 8855139800492854706200) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 1026919677798334516) (lf 127008023060679) (lf 127008023060679)) (node (lf 2040009) (lf 126452293746764) (lf 2040009) (lf 2040009))) (node (node (lf 3422740499) (lf 1008889888475185176) (lf 882796790993436704) (lf 3422740499)) (node (lf 11745452199) (lf 1116976278525394968) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 8265006136212335362102) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 666607513789169672) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768329) (lf 98965375369268) (lf 1071957878195994672) (lf 18143619768329)) (node (lf 34638307581975) (lf 864776896402423836) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 6040420410) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293453) (lf 8781442887394336833544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3195205) (lf 6124994653782087483412) (lf 1204363)) (node (lf 2885984291) (lf 117656804606038) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695665) (lf 864785691555921964) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603336999258325028) (lf 1080973869248512072) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 702640716170477700) (lf 3359091) (lf 7010510428015306260502) (lf 702640716170477700)) (node (lf 12416589989) (lf 8855247886883911794712) (lf 12416589989) (lf 12416589989)) (node (lf 1477224663142137864) (lf 8265042163909842763828) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16175177901) (lf 1035945570495938646) (lf 16175177901) (lf 16175177901))) (node (node (lf 29139004465171) (lf 900805696441352220) (lf 1071961172301299744) (lf 29139004465171)) (node (lf 12953460911) (lf 6715389547731715719196) (lf 12953460911) (lf 12953460911)) (node (lf 101553901283135817486237712) (lf 100061598548022) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 25233924214) (lf 6272568599774962565128) (lf 25233924214) (lf 25233924214))) (node (node (lf 50031738740763) (lf 1008906381418037302) (lf 999906881764573252) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 963856087936237596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1646745) (lf 131948912263226) (lf 1646745) (lf 1646745)) (node (lf 3277079) (lf 7674737322161552801800) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 999880487445200916) (lf 4630683653)) (node (lf 1351717) (lf 8456454151) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1008900880974053420) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 9150593976835685220424) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695883) (lf 3383707) (lf 999900282413105174) (lf 1695883)) (node (lf 11611234467) (lf 1080947480969297944) (lf 11611234467) (lf 11611234467)) (node (lf 14027399305) (lf 8855401024664405458996) (lf 14027399305) (lf 14027399305)) (node (lf 62129856716849) (lf 136347898544218) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147957909) (lf 1080949681804935196) (lf 8191210142822503530532) (lf 12147957909)) (node (lf 3959873587) (lf 810733700873879580) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 8486511180285328752694) (lf 6107619411) (lf 6107619411)) (node (lf 17249018097) (lf 747672307484590088) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 123151745237003) (lf 7674737355146901635140) (lf 18143888187405)) (node (lf 136902151184565) (lf 1026906483659063324) (lf 136902151184565) (lf 136902151184565)) (node (lf 1567305452923486236) (lf 900825483691229248) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3260709) (lf 7231790286609372577804) (lf 3260709) (lf 3260709)))) (node (node (node (lf 581639) (lf 3277149) (lf 999900282278887444) (lf 581639)) (node (lf 12148121765) (lf 126452897923174) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 9150620983040286703660) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 123151745499212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 9060728843) (lf 891797393312579610) (lf 3288604689)) (node (lf 103915460059277) (lf 8855337958876459368472) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1080962875072053300) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 1117019159881777254) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 1026915282100977708) (lf 7305793449980110340134) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 9150404801462079504412) (lf 169328347742228) (lf 169328347742228)) (node (lf 47834326425623) (lf 1008911876090232890) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 8781388844198808289288) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 1035933474257109003) (lf 4228128799) (lf 4228128799)) (node (lf 12685058205) (lf 1116978477951549468) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340878) (lf 105561572606016) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178801) (lf 8781325796003048243212) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3211583) (lf 7231916387398939181068) (lf 548883)) (node (lf 53330676293661) (lf 9328869452) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015575691422) (lf 864785690750566444) (lf 105015575691422) (lf 105015575691422)) (node (lf 1876195) (lf 1026926276613275712) (lf 1876195) (lf 1876195))) (node (node (lf 1155211) (lf 3244399) (lf 855766396733489174) (lf 1155211)) (node (lf 15503581351) (lf 774702702684110872) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 98964502691892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878283) (lf 1008923970718351446) (lf 16040878283) (lf 16040878283))) (node (node (lf 10134659219) (lf 1035911486239457304) (lf 891806189405683744) (lf 10134659219)) (node (lf 16040452263) (lf 8855446045267516456984) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 828743704423596040) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261025489527685128) (lf 1035926879402246196) (lf 8191237171017337569328) (lf 1261025489527685128)) (node (lf 11437512780695877238806) (lf 8855301932278463594524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843415) (lf 131948912148538) (lf 1843415) (lf 1843415)) (node (lf 3244303) (lf 909828288926007304) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3211591) (lf 7674521155976508391444) (lf 1597587)) (node (lf 3422871587) (lf 1080981567373705302) (lf 3422871587) (lf 3422871587)) (node (lf 1153027620231151792) (lf 8855301941074556616748) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 125909316706469) (lf 8265105225299742343240) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 3252619) (lf 8191102048734865047574) (lf 253969)) (node (lf 1515685) (lf 819738700165857304) (lf 1515685) (lf 1515685)) (node (lf 14027399367) (lf 900818889976905780) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574799) (lf 1026943867054456922) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10182728842672787832836) (lf 85770967400476) (lf 1071964470836232224) (lf 10182728842672787832836)) (node (lf 16174686381) (lf 774704902915325980) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 1080963973643862070) (lf 132506252353743) (lf 132506252353743)) (node (lf 2105593) (lf 7231799291609604079624) (lf 2105593) (lf 2105593))) (node (node (lf 85232590957989897410068490) (lf 1116992772206690358) (lf 999907981276201030) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 1035913683047907356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711753881) (lf 1117015860944044090) (lf 16711753881) (lf 16711753881)) (node (lf 3162395) (lf 8191291192222633558024) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 828753600833699860) (lf 11074084997)) (node (lf 29140078338053) (lf 1026943867054456843) (lf 29140078338053) (lf 29140078338053)) (node (lf 15235342531) (lf 963864884297777196) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 1026930674659786824) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433759) (lf 3506559) (lf 7453340372176197894166) (lf 1433759)) (node (lf 26941055131685) (lf 864774696439644184) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1026919677798596660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723467824) (lf 9150621011627589025888) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12147925125) (lf 810742494416699399) (lf 828755801064947750) (lf 12147925125)) (node (lf 3959840787) (lf 8855247889082935050268) (lf 3959840787) (lf 3959840787)) (node (lf 1761491) (lf 8855464076158700388406) (lf 1761491) (lf 1761491)) (node (lf 17248952513) (lf 855758700152094728) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 126450682773515) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 85770363420700) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 8412616123096857378880) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 8191020978444014092300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1630343) (lf 3277151) (lf 7674728321559367811092) (lf 1630343)) (node (lf 15369412773) (lf 136348502573176) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1116987274044571692) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 136347495645260) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879456909) (lf 810731504870522904) (lf 855785094605422618) (lf 11879456909)) (node (lf 103915460010125) (lf 83568924131352) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 963870381587251254) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 5682227753418909384712) (lf 2023651) (lf 2023651))) (node (node (lf 100615985504407) (lf 94566456066059) (lf 8191246172719034187814) (lf 100615985504407)) (node (lf 103915996995733) (lf 85767007715356) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104422856248672278) (lf 1116998268757737530) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 7305658325498614562824) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 105562176995392) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 810742496027377708) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926440472734) (lf 8486466149786613104704) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309873) (lf 7231817308207136849932) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 909828289194442764) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 125351037075467) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 94564040261676) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 9150666030031676768320) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3342703) (lf 936831191234117654) (lf 1155085)) (node (lf 12416508069) (lf 774702704831594520) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 864790090541957172) (lf 1646665) (lf 1646665)) (node (lf 130857723248810) (lf 1117010363385856086) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10403111059) (lf 774704907143184412) (lf 104465953177632) (lf 10403111059)) (node (lf 62126769446957) (lf 8855464059666025971736) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 900819987072614454) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130743) (lf 7453151213295266594824) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416393367) (lf 98965107228724) (lf 891817192172601406) (lf 12416393367)) (node (lf 101717107859607) (lf 7896107269240841109532) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950551) (lf 1008923970718318650) (lf 16711950551) (lf 16711950551)) (node (lf 3178773) (lf 7231979435594699227144) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3342663) (lf 7231817312605183361044) (lf 872488965)) (node (lf 12013838499) (lf 123151745499147) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 7896107278036934131756) (lf 4765294659) (lf 4765294659)) (node (lf 1062975421309026468) (lf 9150548940839411433544) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9961593097067841011718) (lf 3449251) (lf 828759098526138390) (lf 9961593097067841011718)) (node (lf 1450121) (lf 819738703521300504) (lf 1450121) (lf 1450121)) (node (lf 13490512009) (lf 1026919677798481972) (lf 13490512009) (lf 13490512009)) (node (lf 13503584177088541540430) (lf 123153758814298) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 99516339626131) (lf 1008892084880637963) (lf 1071971067906097184) (lf 99516339626131)) (node (lf 16174686353) (lf 8486276978811053899804) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 9150548930943806783542) (lf 132506252353681) (lf 132506252353681)) (node (lf 2105533) (lf 8781325793804024987656) (lf 2105533) (lf 2105533))) (node (node (lf 85772310036618) (lf 109960223064122) (lf 999913478834339920) (lf 85772310036618)) (node (lf 101717107974297) (lf 963856088204754972) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232909905947) (lf 1117018059967332410) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 5682263784414951669772) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 7305676346494193844244) (lf 13221601413)) (node (lf 10773132750418740527108) (lf 1117015860944044039) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 1008900880974168108) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 1117002667207360584) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 100064618266635) (lf 7674728322658879438870) (lf 1187857)) (node (lf 1351106279510458404) (lf 8486367048604578218008) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113263322349706) (lf 98964502954036) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175177937) (lf 1117015861346893920) (lf 16175177937) (lf 16175177937))) (node (node (lf 47830433718291) (lf 94561892663303) (lf 855785095410728998) (lf 47830433718291)) (node (lf 12282388643) (lf 7379517370382741323804) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 1035927978309894198) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 936823494652723208) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 900825487650652224) (lf 86321998758028) (lf 86321998758028)) (node (lf 1414164371814629402) (lf 9150593952646429409308) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909938767) (lf 900825487046672448) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 6124994649384040972300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 8191246162823429537812) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 702645108646051864) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151028807) (lf 8264961099116549947444) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040039) (lf 1080987063388209228) (lf 2040039) (lf 2040039))) (node (node (lf 14027202705) (lf 900803493189844999) (lf 999900282681540634) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 1080947480969445400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 1035927976698921014) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 6493884492663606050824) (lf 1859763) (lf 1859763))) (node (node (lf 6715326495144419672198) (lf 864790093561856052) (lf 999900283755282474) (lf 6715326495144419672198)) (node (lf 103915996881045) (lf 1026906483658801180) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134423) (lf 109957203165242) (lf 14430134423) (lf 14430134423)) (node (lf 3227913) (lf 7231889363602151653384) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 963880277192015879) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956063) (lf 9150395803058917769260) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510338081) (lf 1008911876090445888) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 855760899175350284) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3473719) (lf 1071933684510359564) (lf 286725)) (node (lf 14966841503) (lf 1026930675263766600) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372719) (lf 819749695282135084) (lf 106115691372719) (lf 106115691372719)) (node (lf 17248821471) (lf 105561572720704) (lf 17248821471) (lf 17248821471))) (node (node (lf 13490069641) (lf 3506533) (lf 828747003898052630) (lf 13490069641)) (node (lf 1324114368157466630) (lf 8264843990133075312664) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 98531217821732469624815622) (lf 98961147248692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876169) (lf 1117018059967332428) (lf 1876169) (lf 1876169))) (node (node (lf 3422724115) (lf 963853892201398296) (lf 765703198936973344) (lf 3422724115)) (node (lf 11879702695) (lf 8855401009271242670104) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 864791189114060854) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 8190984947447971807240) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 98961147199499) (lf 891813893100847152) (lf 1253401)) (node (lf 846777897163456660) (lf 7379562406379015110684) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430036119) (lf 1117002666804314170) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 7305703361494888349704) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3522881) (lf 8191210129628363997196) (lf 1204359)) (node (lf 87046201075363972785569808) (lf 136348502523980) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744825) (lf 1116987273641410604) (lf 141300197744825) (lf 141300197744825)) (node (lf 55531981545509) (lf 1008916274136842312) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 95118293082253) (lf 3482023) (lf 7674584207470803320854) (lf 95118293082253)) (node (lf 12416508041) (lf 774702707247513624) (lf 12416508041) (lf 12416508041)) (node (lf 1477224663142154308) (lf 900818886621462580) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1941733) (lf 9150593984532266614870) (lf 1941733) (lf 1941733))) (node (node (lf 7748434236364146507923) (lf 85765799510023) (lf 122058139484192) (lf 7748434236364146507923)) (node (lf 1369155863667154960) (lf 1080947481909264408) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 53331750363153) (lf 9150485880549023481910) (lf 53331750363153) (lf 53331750363153)) (node (lf 2039929) (lf 675614713043927048) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 963870384875814966) (lf 891820490707484740) (lf 1269787)) (node (lf 135802505322663) (lf 8855337961075482624028) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040033) (lf 123151745499194) (lf 2040033) (lf 2040033)) (node (lf 3162391) (lf 7674728314962298044424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 3490121) (lf 882786895388737556) (lf 2483134469)) (node (lf 12013887651) (lf 131950724382810) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 900814491930394668) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1117002666804461640) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 3219847) (lf 891813891356016662) (lf 1695889)) (node (lf 10994520700901422022666) (lf 83568923983896) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13490495625) (lf 963869282344288308) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 126452293746778) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537345173) (lf 1035913683047514123) (lf 891813892295540772) (lf 10537345173)) (node (lf 3959857203) (lf 7084360458003596869660) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 1116992771199811638) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1720444884563640382) (lf 7674539163777948139528) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214830107) (lf 9328869434) (lf 7674737351848366751806) (lf 2214830107)) (node (lf 16711622839) (lf 9150548916650155622428) (lf 16711622839) (lf 16711622839)) (node (lf 794701) (lf 1117024657037197370) (lf 794701) (lf 794701)) (node (lf 3178789) (lf 6493920523659648335884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3490135) (lf 882806691967041556) (lf 73735)) (node (lf 99517413499043) (lf 1080990363466727526) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 1008900882987483180) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 127008828350631) (lf 1080981565829988428) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 126452897726475) (lf 101165404782618) (lf 2214731785)) (node (lf 97318390292621) (lf 900803494398197784) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1026919679543509044) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107209818288) (lf 1117018060370149476) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447049751) (lf 94564040146951) (lf 999900283486847014) (lf 47832447049751)) (node (lf 169328347856932) (lf 8412535038512355262492) (lf 169328347856932) (lf 169328347856932)) (node (lf 14094467220) (lf 105558217064506) (lf 14094467220) (lf 14094467220)) (node (lf 3260675) (lf 7231862342004387381256) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1008911878707740736) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1035913684658733084) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 1035933474257207360) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 7231799293808627335180) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 7453232280287582666764) (lf 286731)) (node (lf 35736342732825) (lf 109960223506504) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565935550622) (lf 8855256905078282829868) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913040483) (lf 1008911878103760960) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 3424615) (lf 747680004065984534) (lf 221195)) (node (lf 12282290339) (lf 9150287705672744402968) (lf 12282290339) (lf 12282290339)) (node (lf 127007486173379) (lf 1035926877187293236) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117024664420122824) (lf 1117024657037197388) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 5570224147) (lf 1008889888743620632) (lf 891803990382395424) (lf 5570224147)) (node (lf 12819226795) (lf 83571340165144) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 8412580088802280210486) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 6051198663690790535176) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619751945) (lf 1008905281637974068) (lf 7305766433879904206896) (lf 18143619751945)) (node (lf 65424633159703) (lf 8265006121918684200988) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 123151745384506) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326221) (lf 855785093397463048) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3293509) (lf 828744804740546580) (lf 1335435)) (node (lf 3422855203) (lf 1008923973335646294) (lf 3422855203) (lf 3422855203)) (node (lf 869299194305118384) (lf 864785692495446060) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 195719848296484) (lf 1117002666804346952) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 774698310208405636) (lf 3391859) (lf 7231871356900223533078) (lf 774698310208405636)) (node (lf 11879620745) (lf 819738698957897752) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614661) (lf 8412616116499787612212) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 9150666042126304673878) (lf 15906676909) (lf 15906676909))) (node (node (lf 29139004497941) (lf 85770967285788) (lf 891820483057057824) (lf 29139004497941)) (node (lf 132504104607919) (lf 774704901707366428) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901350691461298487312) (lf 1008906378532192310) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3080313) (lf 6493929528659879837704) (lf 3080313) (lf 3080313))) (node (node (lf 85231410240267290920763402) (lf 1035927978913873974) (lf 1071964475802632260) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 85767947386908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2039961) (lf 136347495645242) (lf 2039961) (lf 2039961)) (node (lf 3293463) (lf 8191246156226359771144) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 828752501322055700) (lf 4630814725)) (node (lf 29140078338083) (lf 9060728922) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235326147) (lf 1035922479140929580) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 1008916276150272072) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1302663) (lf 3408255) (lf 1071957876451164182) (lf 1302663)) (node (lf 11745452195) (lf 1116976278525132824) (lf 11745452195) (lf 11745452195)) (node (lf 14027399305) (lf 9150548929844295155764) (lf 14027399305) (lf 14027399305)) (node (lf 202317723713616) (lf 8486529217773582450784) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516339626117) (lf 1116978478555529244) (lf 7674728330355460833316) (lf 99516339626117)) (node (lf 3691405347) (lf 8264952078723155656732) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 8855446061760190873654) (lf 5839151171) (lf 5839151171)) (node (lf 17249018081) (lf 765686706262507528) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830101) (lf 123154631229498) (lf 8191246189211708604484) (lf 2214830101)) (node (lf 12416622745) (lf 1035913683048022044) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 7896107289032050409536) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 7305577262904345001996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122439) (lf 3342685) (lf 7305766418486741418004) (lf 1122439)) (node (lf 11611185285) (lf 126452293746699) (lf 11611185285) (lf 11611185285)) (node (lf 13490495621) (lf 1035922480751755308) (lf 13490495621) (lf 13490495621)) (node (lf 135805189808295) (lf 125351037190220) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 702645113813434392) (lf 936833390257373210) (lf 5436088337)) (node (lf 97318390243469) (lf 9150485864056349065240) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1116991672091082804) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 1117024657439916144) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1035922481355735084) (lf 7674728331454972461094) (lf 84023517546408279781031942)) (node (lf 103916265447603) (lf 819740902544556060) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232641372183) (lf 1026926274868150330) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 6494001586253917896712) (lf 3449251) (lf 3449251))) (node (node (lf 6375612447) (lf 1080969471201902599) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 810742494819418156) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926440472734) (lf 963875879414054976) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211569) (lf 693631310576697356) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 855785093665898508) (lf 548899)) (node (lf 35736342700049) (lf 123154362794060) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 900814488306401324) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 8855473088855513284672) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3260783) (lf 882787994900365334) (lf 1269899)) (node (lf 15503646887) (lf 7084324427007554584600) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 7379562419573154644020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040878251) (lf 1026938369496268886) (lf 16040878251) (lf 16040878251))) (node (node (lf 10403094675) (lf 1080947482513244184) (lf 101166881308704) (lf 10403094675)) (node (lf 16040583343) (lf 9150593950447406153752) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 864791192469504054) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7010429355525432049672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527668744) (lf 1035926877187244043) (lf 7674737344151785357360) (lf 1261025489527668744)) (node (lf 101717107957911) (lf 9150449837458353291292) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761481) (lf 136347495530554) (lf 1761481) (lf 1761481)) (node (lf 3260687) (lf 936849886690279432) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3227975) (lf 8191029990041315360788) (lf 1597603)) (node (lf 6644097059) (lf 1117010364392734806) (lf 6644097059) (lf 6644097059)) (node (lf 1153027620231119024) (lf 9150449846254446313516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 8412679177889687191624) (lf 15906676933) (lf 15906676933))) (node (node (lf 647185) (lf 3375481) (lf 6494019608349008805910) (lf 647185)) (node (lf 1351817) (lf 8412535036313332006936) (lf 1351817) (lf 1351817)) (node (lf 14027399367) (lf 963869282075770932) (lf 14027399367) (lf 14027399367)) (node (lf 69826438291535) (lf 1035951066443415642) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182836929063844724740) (lf 85771235835932) (lf 936857579513495584) (lf 10182836929063844724740)) (node (lf 132504104607917) (lf 7895981168451274506268) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 1116992771199696950) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018041) (lf 7305586267904576503816) (lf 17249018041) (lf 17249018041))) (node (node (lf 87421711769747) (lf 100064618856502) (lf 1071965575314260038) (lf 87421711769747)) (node (lf 9076653868811560468630) (lf 1080949679992700956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867253129368) (lf 123153758814266) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3195163) (lf 8781587002582412951560) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 7305658332095684329492) (lf 13221568645)) (node (lf 55528894341157) (lf 1035951068658057312) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 8265105209906579554348) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 1035937873914544200) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695903) (lf 3539327) (lf 7674701301061115166742) (lf 1695903)) (node (lf 26941055131661) (lf 7896071238244798824472) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 1035926877187555380) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17248952559) (lf 1035951068054077536) (lf 17248952559) (lf 17248952559))) (node (node (lf 6641530511650192507012) (lf 810742494416699403) (lf 828759099599880230) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 810733703289798684) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 1026920779055136822) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 882780298318970888) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186389) (lf 136348502523962) (lf 103914386186389) (lf 103914386186389)) (node (lf 9150449853405433594008) (lf 8412724189696705167388) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825498701911) (lf 8486403099391829803072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 8781316788803793485836) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3318163) (lf 8191237155624174780436) (lf 1122313)) (node (lf 15369281669) (lf 136347898544139) (lf 15369281669) (lf 15369281669)) (node (lf 47833655337027) (lf 7379517383576880857140) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892581) (lf 8456454220) (lf 1892581) (lf 1892581))) (node (node (lf 14026940557) (lf 819738704125280280) (lf 891813891624452122) (lf 14026940557)) (node (lf 130303739076749) (lf 1008889885857775640) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 100061598400566) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 630578716770140168) (lf 2023635) (lf 2023635))) (node (node (lf 118209782161559) (lf 819754097288069172) (lf 855785095679164458) (lf 118209782161559)) (node (lf 99517816152213) (lf 963856087936090140) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 105561572507706) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3383707) (lf 7674593206973476683784) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 105561572507659) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 810742496966901804) (lf 35738356244511) (lf 35738356244511)) (node (lf 122609909481630) (lf 8855401031261475225664) (lf 122609909481630) (lf 122609909481630)) (node (lf 3375413) (lf 7305604284502109274124) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 936849886958714892) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 126450682920971) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 1008900880973905964) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1080969472141819968) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3375473) (lf 999881586956828694) (lf 42334217805837)) (node (lf 1368229) (lf 8264916047727113371672) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 8486367063997741006900) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723052202) (lf 117656200626262) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 12013723795) (lf 810733703893778460) (lf 107764488110112) (lf 12013723795)) (node (lf 62125695672337) (lf 9150611964845915668504) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 7674512142180183867400) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 98964502642699) (lf 909831590682116158) (lf 10268876937)) (node (lf 105015642841255) (lf 900805693421453340) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101255833) (lf 1026938369496236090) (lf 15101255833) (lf 15101255833)) (node (lf 3195157) (lf 7305766411889671651336) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 7305604288900155785236) (lf 1409359877)) (node (lf 15235063971) (lf 123154631229530) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 900814489514475564) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 963880279876485192) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 3473785) (lf 7305703369191469744150) (lf 1187979)) (node (lf 1515657) (lf 864774695634288664) (lf 1515657) (lf 1515657)) (node (lf 14027399365) (lf 1035926877187440692) (lf 14027399365) (lf 14027399365)) (node (lf 1648386740300070990) (lf 1080989262411497562) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 10537312403) (lf 1008892087766876188) (lf 828753601907441700) (lf 10537312403)) (node (lf 132504104607889) (lf 8855211860285916020764) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670280) (lf 963870384271835190) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1941693) (lf 693629111553441800) (lf 1941693) (lf 1941693))) (node (node (lf 86871821664394) (lf 109955995090955) (lf 1071971072872398928) (lf 86871821664394)) (node (lf 12953526455) (lf 8265105201110486532124) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 125352782102586) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 666609712812425228) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 828759098391920660) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1117015861950873696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530236715075) (lf 1035922479141044268) (lf 55530236715075) (lf 55530236715075)) (node (lf 16577781927) (lf 117653784674380) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 105562176487435) (lf 8191237156723686408214) (lf 1140957193)) (node (lf 1351106279510458380) (lf 8855301930079440338968) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 8412724202890844700724) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057660081) (lf 9150621013826612281444) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30238650343447) (lf 94561892663307) (lf 882806693175001126) (lf 30238650343447)) (node (lf 12282388627) (lf 819740899189112860) (lf 12282388627) (lf 12282388627)) (node (lf 1728709) (lf 9150666024534118629430) (lf 1728709) (lf 1728709)) (node (lf 3195139) (lf 999873890375434248) (lf 3195139) (lf 3195139))) (node (node (lf 103364630364308) (lf 900825483422728203) (lf 103364630364308) (lf 103364630364308)) (node (lf 1414164371814563866) (lf 1008892086894460956) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364451415) (lf 963875879145537600) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 6272568601973985820684) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760533807327459983364) (lf 3375461) (lf 7674755343157132083220) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 7379400274593406222360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 8412535051706494795828) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892553) (lf 1117015860944044108) (lf 1892553) (lf 1892553))) (node (node (lf 936845489248239752) (lf 900803497418096664) (lf 747687700647411744) (lf 936845489248239752)) (node (lf 8707709976289488486540) (lf 1116976278525280280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 1080963973643714614) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 828739306377019400) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 864790088797028363) (lf 1071957877793341482) (lf 7895918115861830975622)) (node (lf 846777897163571364) (lf 1035913683047759900) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967038151) (lf 1008916274136809530) (lf 14967038151) (lf 14967038151)) (node (lf 3260681) (lf 7305676339897124077576) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 963880280480464968) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 810742499382820908) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1026926274868363328) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 882782497342226444) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p39464 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231445a8779106e4d342415355874a10529a9c6cd24d54d46039830701b54d3e252852aa68f07cc0479346a69b0024040534b8a0e17da9a4c38d25014d1e085838d25994d161c48414a68313bc033844326814d0e03393418946121299fc4b50cc2126299ec74308094cee05e8791118a1de4040533980ce06340b540ad81860324056479b8f3602f2900c5ff24014cde3be8856a66b1e4405e5269a4d20c9a999c743083216fc70353318dc6151a997d271050d4c5e98b80bca65b054c2b348af919222bc379478d81421e343ec532b87fe35aa3cbc79701794c8e0339322a6531df43f8532781ce020e0338082a64b06840ef5323808201f2990c18d01ce4a0298fc06724cd4c7695b80a0a637106419352a78bfe14c2940c067254e21dc3ec82850026001c94052a780ce1e043d792a6a5334a64144531987f233da98bc797102f226440b53158f561ee2943c019017a4a1c3af47e590ee1f92989c0d90a8d4c4603882050b0605fa987c23b05fd20f640e883ca56f4adc05e47938f2602f2944c3d9017a4a240d75201817a14c49008790a5bf00fc03380e7038601fc96f8132a61b4bec20f530ba5a20872984c77d0f110b1e1ec82c6a60f0c24208530581220b1a981c3f908354c06467880f9192203a97fc8990fc54bf642e881d0f1d4b063f2878d90ee1e32177c09501ea0bbc96052fb9176208a3b5c76b10b94be643b8768a5ef1094206523f896e150a406d23f101922ee45e88ba8f331e6405e52f583120da2979c34706d14bc615a8302a487106c921880ca5df493c1b352ed8e1e175c3a452eb868e0d9a974c1ff08294b9e06a880aa5cb1ffc41488c323c94b8e38292c8837f07f40df52e1869a0ffc1ee48cb919a232c92a52df8f3e231c3bd4777868e0f743bb880ca5bb142406d52db8a2a17ca94ac0f325294b6608b9282a4c7030c0649262a5af01ac3cb87d7017a1adc14552d585924b4e05e92870fbd1f7646287dc8fab22d43ea52d18f861df645a877ca58b01ac96252cf831a0872966c069017a4a6c0b752cb81ae1052964d24f0e554b1e3ef92a106494b1601f807c8f0f231c3c3526ba4d60c92057c095015d4b0e8f4887ea583016c05552ad812201ac11992ad05924afe3e992bd918e1f7a94cd2990fa902be07b80aea57701ac95652b983d2071405e80a3256f1e444628784a56b038c16d8324a52b025402880aa8fa3014402981e28edb20f43b5c0bd0eda1e6a3aec7d10fb21d743b5877910764a52959c79501794a5694a8080a56322d441b52af8fb221dc41d52ad84660a1a955c2d3015d4aa6221856f09154a9e03e800502d14a96050832325471e1c950c8c70fdd4a7e04d850301b54a7694d80bca52f4a5c05e47ab916a1eaa94dc7ab253322d43ca52978f2e48340b447f58ed61fd294ac00909094a4e04a80ae8f4f23143d3476180d21d82948c0690082039c0c6926780fa02f49338778a51f22643dd528d812a02b293ed27d0fa14a2e46287d08f6f231c3db4833918a20ca944c7b7250f231c3c952858f7e087a0ddc09703751d9620a830908711d8608580bd0f221e4c3ca875d0ec21d943df87b70f56087c0d885d102d54a0e0ff880a8f5b1eb444c87d6a50305a403e927f8f4e49f64628778a4f7087409992798f8249de463879ea4eb1dac3ec527381de0872938c7d9017a1dac3cc41bf812e06fa937c233050906fe08e81bea4db0c8c935c0bd24d31fb4933c8c50f2149961588438a4c7016405552618186229606284148ee31dc445251eb84ea4862405c097037d103e38291ea881b103c06a840c8eeb1dd44055235a46a2032121c243048a1c0292fc4750c1a19c292ed24124b71ddc465525982ee0eca92bc7070e5149563828748a46348c44065253868e49463968369249f22e43fcc8c90ff11dbe45d876f1046106a431c8630eef1ddc45b872ca49b1c4c23f8572a4970d5c1c0524982520da2923c7050e59491611f8038a4871ddc40f52418e221d2291fc777103e107291ec41d072648ee40f8801919a200291cc14703bd1fee3fd841d0ede208a91bc8cb246b23343fb5233868a0da2458c16307251ece45886f28ee71dcc3d95231919a22da917c76f100a0e4a916c8cd10c50cfe45e87fa865f0cfc19780daa4571c5c914c1630ae9489e18782d0a44b0c8410b841e9057119400c882b118a1d6a911c7450d9e488646588cd113d152645d88bd10f114fe29f80c70a91487e38883fb0721487611d82e905a1162e2c6858b024d486e1bb811902ad47f622891fca4330f2490bc3e506fd485619292138fa223143f6521187ce1d02907c839241b22643d6520b892a194c32e8700a41303340698038847f08f411f8700a40f01d42858492a40b145406d5203906648064628852a3ff0c2c36451fd8136142c26e51fb8136112c8fd45f18a0a01d42578449092917b62f880d70bd9130e03780fb098602228fdc50309b947e613e826b007147de1f78740a3eb0fa43a051f384820b428f8c72b0c5647be45c88819192220229cc6ff0dee07f40ff83b08a6714cc29c80daa3db1c1433886b123d71cac3a388b723d3233446551e78e121cb28f2c70b0e59478e2ab85590071478639686eb06cd477e18e86d4a3bb0d341fa83daa3b709041868298a3b3147c8e951d7863a0b728eac5210a4a39fa8e9c47f094d) (ReplayFast.packedGroup 6 0x2843e0821ea817048c0dc540983ee0e340b454078b0606129b3c23326cd5016072804909ce02929dcc6a727714b1e16a822d258d500e3bc8080a803017494953ff840e17d29bcc4cb0a8d19a631193788cc7198c3348700a7fb134404453fb88aa114c38053f9907a120a944c09125114fde1f6837ea4d302441ec9268a4fb49f414353f5896a12629f9c2f325254fc625a8492a7df0af47ca53ed8b0e06029f5c22b264649f414252afa55e0a2a9f4c35706fd4f9e25d8088a7cb144424d53e389ea13c48dd91b10cb24f862598494a7bf071410e53dd89e621f29edc0710406036a9ecc059252510ae2158740a7af00f425284e700fe4c2698480a2a7ab08140be53d3884a102a9dfc01b25194a163d39284a72708cc048806b25661f549c946e58faa4efa36fc6e50dbe1d029e8c0df007a01f29e7c3d903e606ba9e6c309040e4daa9e5c20724094c8611682c92642097a9e4c6c9278f186c35053c5887a120a9e1c11503094f060bf803509254efe1c4926ea77b087c05187c18f0e1f029ccc51527314eee1d483a10e01481618b9204a773185435052afa55e12229dbc0a102664ed63d08788a7671a9435052d1a5a2087a9d8c0a3275f171c10f53ad868e0f6a9d5c4e701454ea62828492a74f0d9c3fc882108354e962828540a7471b8436e874085ef0314061841085eb0bdc17a8740884f109c3a053a1806e11ca9cfc13502d61e9c3ce539d8ade05ba9cdc87d25094e6618b86c8a62b05ac98a81b0a72f160c0c153958892126a9c9c2850712102a9c8c5c103614e3e2b4863f09354e3611f827ea717144c2248494a713070409a5387a58a4dee01f937aa70b1aa417d42fd822a05f217cc2fd0e7e0be2963d2c705914e0e0e0928c8de7219c3795381882e102a9bfc77d01054df63be807ca61707a40e1803f26154dd601f937b00f94db635482fea6cf028496082c8a69f49fc03e5343904e1072226c44f089a1c029a0c1f510f94ce602d82f725254cd618b8412a65f20043fb53218f961f82948c0e3008e0b6c94852dfa54e05fa95cc58709721262954d37b25894a9e39183ae876b161c24943ad875a1be41da52a585124a6695784848ec307d43b05291811a4a923c6c08d0f19482e0469366919b01ac99748c980d64a623bbc70b0eed231e07092b8918b01d490548bd89ee4d023aec06d0eb922d60f59290858f024416348b381d64d3a456c4f3254d17a628085e8914f13e4954489d820a4b7a44dc1eb26e9226603a936c912707ac99c489183d64c82447c4f126850206033808080fb019c03e407f80ce01fa0d7c08f035d0a160358284814b023405242c981220b220d8c08f036106d604781b4890f01b4243448580da1212050c08d0141135e04984d6890701b4241448b80da122a244c06d091106ce04781b2851701ac145428980d60a220b7c06902dd05ae034816a82db01a40b6416980d205a226ac09309a9028e04680a28597024416544d9812613623d9c8bd0f65222e45e888e908722f44214805917a20123d8c8bd0f61220e45e888290a3232442847e791921f9a2a9c8b50aa51d8e45a87628f9722d43e547a1916a1e823b4c8c50ed121f646293348eb723143ad484b918a224a414c8c51095209e4148826902720a440947ff90521ffa43dc87d10f5219e43e8866908f21f44234885914e2242422c8a7108921de453888490d32334434486b919a222a40ec81d10d521d640e889c90bb207442e4831903a20c2437c87711351f3e43b87ce90c32264430486d913221d23e2c8990f89217e463885e8ebf231c3af482d918e20b23e4c8c70f911bce45986f290d322b437945cd90d21732435c86f0b99218643685cc90bf21ac2e6455390c2154a3b4c85f0aa500663b480188ecf1d9c00c47638ec600623afc75f00311d6e3ad8018a617039c033930aa4df01ac937533f8a0a4cfa913c099244d486e02f921aa43b026490e44dd81361372059c09501650a66039829885a3026416851f3813247ca24ac075092905f6038817c830701c40c1418580e20612044c06f011102ae04a80aa81630254058418180e206020bfc07102fd06e604b81b8837b025c0de449780ea125a24cc0750931124e03a8492a40f114490351db80e6476a9bdc77b0f3f231c3cf8134a6174c2c03e53798c4200e29bbc7590e811fae45387eaa62f016494652c581d24b1297fc3e705f54a86076841906451f7e95087dea5570144079928c9033025495545dd8bbe177498b8404893701d424d47bba5fe1eea21bc877103110be21b873d085d213e40e884e8f6b23143da478d81c649bc16b878ca5f3023407182db008e02823ecc01925f21f629bac103031205a29b9c09704024daa969c171024d49a696982ca8987015c26140bd817a1b34934535381e24d4a143c06b050d4c6e076931aa6e30b4c9b7c05101e64a4a9b6c0fd0a0a036a9b5c0fd26d3141c06d5367a56e02929b2cb5907f62dc29b1c32d01b51e8e44c87a2a6c31b34296535f81224b329aec8330ef14d0603380930eda4d029adc67b0a854d661e283aea6af15a42fb533f80e64cfa94dc6cb0a852236457888ca5334a6405e484d918e21323c8c067017a1e4446287790102001c99745e98e8617a241bc0bd253605aa3cac0bd0f221e5446288b50ef220dc03f800909054d3605e87910f2a)) (q (ReplayFast.packedGroup 6 0x28c9da8134ab1720dc471859b11b15626abc8f92a837005c003941aab0f17d47af558587ce0cdc21c55838a3e2412ab6c0752ada128c2529072aadb01d40378f1b093e3c62aaac07100de55b2aa9c7392aa6034c06785990b5617d4aaa9581940a17045015555aaaa01bc2518f98aaff1594834557d88e6159aabdc15f02b64a1aabcc4a3094a469aabbc7791066120aabad41d014555ce25191b4aae324342928916a74f0d149d35413887a504a50fca1f28c5558e4168464aaa7034c06795532ac555b6ab4956d1e2a01c4037956f83123cc2ab6c0712ad255ae0378f52aad355a40c6818f205d55a6821818b2125559e14587ad02dd559679c81891e3d558e39c85ab2abe46f2ab0c18d224d557e06980c10a8155769d18546aab7062c0c6904caab301c40378f3b1ebe062479055579f3243340c5906caaab01d48da55538b3217d2aa8c3fb2482553e20d954d904e235aaa5ca0511fe086c4ee5549831a063c81a480990ce2022aa3c07500e201bc8638f93031a4482aa2c91511fe11fc48349d58d5e09e44ea837eaa8701cc038835707655506038806f21963e5c0c69124aa7f034c06094f6aa7b1dfc41c84a30906002403f475d8eba0a1a91ec1f103e648f291dd23b083954ee091811903bd54e60fe95378b0e066c0bf553584560a1aa99c05101e60222a98d209092954be2898494a6ab0c4c9aa552d88961372982c0e325651e2e1ec82d70f1606bc002801326091e2e3de928f0fca1e2c1638007014106d62df81b4a67b07ec99e552b83e2042c0b7552980d207e43cc445988b21c02a93c1d514d554960fb816ea62b07c408581c303124c52a91c21b2a4350cc397551f83ae29aaa8ec1a707b9546e038817f005a036aa8cc8b9110218a2a8bc5552a2b1c8c38052118eae4842a89c3bd28d554462308628a7b31cfc0f093d903bd543e1ad8141070954361fd841caa17017405953c7813602649e355098862541e18c86d0aa0b46bc7cd84a1236d540e7b8915f09424582441c8831145287e50f8888aa03025404c86af04f20c02a7fc26d070d49f693e8080a9fb48b42ba54fb8a421b3aa7cc415086153de36c8546926f537ca768931926e170c49854f5a3d21d1aa79c6a10d461a9436454f18d621d1a81cd043207207147e454ef91721fe497954ed8b96171450a54eb90ee1ff24dcc3e7012a026419b89b8a5cb0d14097836886d70d14972836aa9d3025404b81e2a9cf13ec35ec6bd10de1e62a72c3ff081d538e45c87f925d5538638b88b0a9bf0fa4a6746518ca21c02a66c3eb299927e63b886ce93731ab417f49a193f226e41fc89a093f30fd41ff89f8a99b09b41804ff3a99a3fcaa6ec0c9005a06142cd817ca9b71c2ca6c54cda99a41140e48ffca45f48bc4684ff39fe643a2a6ad4d5072553661c994d78e5a53563ba88c2a9a70fa40f054d18e160d341fa923ca99f025404b81e0a8bb1ecc468503b87ce51727f9d03b039a3fcaa66c1c3038a3f2a4e3c5d5138d532e3b68482a9931ba43768572a98f091c1248700a98b02443cc54c3815e0fbc94654c18bea030c2a254bf80d608ac3ad53e188924f82a5ec4fb0886191c24554bb821620daa5cc09309f221f2a5bc1fb256552d607180ed1ded52ce115825ca9630164a57c0f505ce4a4aa56c1ff037152ae3868746a953144c24c54a78dc65296282854285c70c1417194a384760b42a50c10b03e201a43c992b3259a1d7c3ea84810515478645d91e0a93f015404448cb919622daa4ec62f23de1caaa4dc4e109be3f32a4cc6d1292f1dc445f5495a8664792a08d4110905524e26e86a2a92300f4a47c4e1014552362df84d4a60b0b5c05092c12609522e184840aa9134df43c45487a69e05aaa42c099061e036aa41c0e900f95206081810b1f7951fe091880aa8fb12742a0547b8ebe1dea41bc069106d51e60318038a8ef187439087008fbf0c8c3ef9304a8eb08b416a82c8a8e707f408e8184a8e315fca37c511093129be2858a6ea8db40dc2bf9032a53b07ac94e816ca8d70d5c1f68380a8d307fc187840a85e70bcc07a9292a8cf0cfc411525d87fe4972a32c51523fd518e307862aa8c31934a2fc86b10fd51761988438a8b705141c0545984da0dfaa2bc14d07960e02a1bc7510e8129ae08b81b8928f50dc4a385a714d550b6352874094df114424a4a598e9a1d0250fc7ff06cd275637e863c928f251c50f499787f20f7a4a3ca6f117250b452c880f0b96251c4cb89d4a8ab09e41c2545387960e1aa28c7230b25513e1f28275070d51363a98740a8970d141fd839294df491c537544987ca1d02a23c357070527b6408833f25e526c630a869a932f29bc047809107c24b841ef834713620fcc1fc899713da0ee41f694458eae10caa21c755067610e2a20c30f082150fe45c872ca87b1d543a0543b82a2159aa1cc6190c2e00e2a1bd42d14b150d63969433a5f61072a18c153070950be1a383e0a85b171c50f542b866210c2974c30f25d150a6035883b256249d4a13d2b3001e0a1aa12c09309f621f2a11c4490962124a446c88d0c99508607b941f80ba4a32202c3d9080950763c38834a8371214a0cd35d0101229e034856f114e483c0b754178f4e1e12a0ac61b0d3510de20c8799086e100aa09c04309421214a08d35d00fd503e0fe811d0371503636d83408f83) (q (ReplayFast.packedGroup 6 0x56d41e982bb20e2418a1c7c49d021a128425180710b2a0e3c302906b0e72412c07395490b5201cc82c8071206a241c46c8919088f11fc2b6857108f6111639488b7088a111a2ced3a30a850e3e2ca8071210240dc83b955b04ab034c060802b0036150c23986730b525512127d27f112508de0e288ee821b043411b859d2aa508de3d8806f1e4204342cd85690af216042ca806f00e63c440388f091e2a033c03288e5121a297c8768f1f09e20e3c532838b0f323c8c3fa9275046e192423c872911821dcc0cb82bb1e260ad4787824f0456279c142841907124cd478b424f91ca019420b83bf07920c8c4d5898f049e0954abd423791ca08dc52b4a6580de03bc786438f80e201bc78481eb1e1908de03780731e2201c4784806507160e3c79183430ca104360378f21093a4544ad2806f00e63c440388f091e2a034c78681eb0c0a3c7cab684f1093e03bc39c810d08fe15b42b88237088e024ca968f1c846f01bc78a873900e63c441158237088a3c3c43f88b70c7618b43948a64888f07ac4664445846e08d4434410d80de01cc78880711e1201944718a37071656e41c692b3259a4ac400a810d021e122c32486452b910e3e95992b1091600542238445259a0e3cae4438b8c8e4acc958848b002a111c22292cd071e0e2cae4c72910d222da8a8c5a922a156e62078a38a2a301bcac68f208f63127406980c100de17e44b691510f62150478f4f8190724ac490692b3001a05aa3d8c5f922a225b43d8806f00ea17e424e955f1f593db6013801b0eaa1d04a2483e902ad21e624e806f1f0201bca9f82b51ed91ec63d8896d22a221e424e806f2abe3e0615a8f6a8f6356e4aa9896d22a21ec424e80d3018201cc038806f1f2e3dc4798854703d616dc2b285692a7e1b8c7c88f9b1f0210f427f864701da50a424555b992da454424e80d3018201cc037818703423e5c7b885472a7e56e47cd55c78aca3e4246dc72f123121e68a8955312da236c3d8c60310f21ec40cb88bb00de1cbc48c81a11ea55716039806f0aca3dca46dc49d01a603048a8854111b556e6323867b2b71570e39784ad2b7f211c46048db80de25b47cb95530aca06847d3843d009e236cad8c0b91e0b0aec7c440b980e201bc79c81eb00e63ddc11580ed01724efa46dc06f011a023c46c8f051e8e08440ea88daa77f01943c98799119a1d7c93a86490c8a0434087828510d255ec45b8729123102e6039806f1eee01c479c80cf00ca009c05c847d050e1f4c3af810b10163d1a8a8c96d093a01cc03893bf2b6215940d091512b7e1284ae080e72abe45bc86e822b031a4c8c46c8779251622d423e8286918f023c46355c18aca557c89855bf81a6033c03a955f0be6474285dc07500e201944488fe9217e1e3485d5151893a4efc4b695bf09420ad403a955f22a156fead8849d0aca25b4adf955f229d56fe15a93beab7b17244a755bb8cf6151aadcc915028e17244a255b78ff20db2ad8c96d093a034c06080752b62150483d55b1a77e25b424e802b00361284aaf90752b6211caadac2b520a541c6039905901d208ac0389035019e412caa481eb11224c8c9a483890ef241c49459335050e191c84155b180e64164312863b20a6010411595b105a6097c3e587c90fe21dec15d906301d20c8c03e821b209556c6060801b25263f4cad882db2b670aec83155b18b8e258aad6cfbf03d63eeaacfc03d24cd4efe4b6849d01a603049df854120d5560e2b2957fa18a51b60c6911ea77f159403a849d12da557c9c1d1b3233312848d550ed893a557a814c1db015525b603a806f12da40a47c995792afe40a40378071025206944b6806f00ea40a47c98071218e062cac1502992da01d4038902921da4392814d46d12da56c406980cf00ea40a42f7907ca2a703049df50298a4e147c4b6959f2b5a061c0608075003600fc08190ed22724ed4814938300e601d48ba803f026a1e8c3bf9323258a454c1569198a76b07349da50eda8da56327fbcff721da07248004ff7839a070c7fb55b1834256b2ad7c68308e51bae37886eb0ae556b6a36849d2b4b554c2db546dab3e12944b6807500e25694a3685652b57436c0c6912ea8db5694acf896d00e256a40c7818d28d956a603a80712132569e0c59048ab4b166cac155a38e0a1d12ad0c5690be9567e03a896d00de18047ac559d8d1e0ad431f8f671e9308ac466496d8a4a25b428f8a208d5700ac00d86ab08e525b6251851b0a4e14944b686d71e9156661fc92549e93034c067807300e201bc03285f31ef23cec7dc86472b223d2404781f10f3621d435c5591804e033c405496d893e128c06980cf00de25b42f98fa8ab1707c4a5d529d81a2033c7a7c42108252376032838d11ba4a724b7c37907d2051c1eb496d893a5644ac5849f0946147caa980d100de00a43a0959907de0fb416882bb056a19ec341959d2b3e1cbc45c888112da3d3c3008f5092db25bcacb896c9e9f0b543008f4eab3f25c44cd825714c9567603786011e95566e3fc8366ab33172449755978c1e18a2a77d4ef0e5d5656aca8f0d1de207147855595ab2a3bdc0e48f3eab2b07340e18ef4ab27095c317558b893e128c0378f910aca562aac8c02b0036563e31b8472ab1701bc7cc851b0a4e555403780711e623c54081958d0ad2562c0f58f52ab1b034c06785f4a76b) (ReplayFast.packedGroup 6 0x1cc03884a3206a41648299063210607e411580e9277f191c47388cc8c6302e42e7807500e21274015801b0abe164c38f86f901a6159423986370c6218ec0688029070a0fac16886830d921a7283cc07300de3c443238f22a0a301c403781ef03f23c9a03cc0e900ca473c959818700f24ac49df848b00260a0c966442b885a10aa3b5c76b0a5d08de05c8075046e159483d807500de3c6c038903309e61274015801b20f211cc31d9051116a4122aadc22b050941e60698075012654b483c54c98d66192a82ec07500e21bec37a85928dcb1acc1fd94aa846f4cc405c849d21da159403a806f0d5618243a085f9019e0304038802700363c6c819904903f20634a6185a90b4e08dc0dc806f00ea3c6c0389033031a039c039905701a200a40e083ef07d20fb410f82d107ae1f0c372905ca66b56fc2535331a66a127405c807500e21594834902f09fa07e42b7904300e240bc0378f1501a60304032818d034a236448391cf0b2a4cc482f533580ea01bc2b292c99e2a41a4251906aa4e313f403281f90ade238c8e7c0e910fa20dc3bc800500f946561c5840ea2a301bc0398f1100ea3c6c015801b0db211cc79186730c8e28ca86fc5ff0ade28ba840c02700360fac1f78156a0ef08cc4665071a9d618ba355c0d301821aac2a15029858647727d4c1eb00ca0e3420c828511be49c2465c8cb248d3d160dc8f448fdf1f243f740af8182006ca6180af1f1b1ab43a04f8b8182006c814444581a201bc01482d305a2111477c82d51df53c1e38592c92465111616b82db1ec1043616c8f7a817302e4086849d00de11147c686051f323d7c0378f0705763e2a783c07100de3cec0f581a101a603040768f070a861b7636e8f6c9e0f01bc0398f790e72068403a8faf01a6030400d854327461b641bc94c31f720f5c78384ff0c8e3e9e1c4808d11913e36222810d00de3e9c7c68fb5093e15947d44f2181a201bc013801b00520de40ab856507de0b447be41d79e4208cc048807100de009c00d81570aca1d0479a81d712de3d0c1c494a09f1b3e3405c4fa7888a01bc03a80b91f5e3e3606980cf1ed716542fb4f1788223e7a222c0b9021a127403a807300e2111425284a10b2a16a42d38f1722e6438c89b80e7031a07ac48c89070e121ca445b91e912364d243a44f1780ea01c43028609236a439489c818d1232241c3848729117222dc3fc922d0dd614a43a0837906d223d2294c0d30182111e36e8542888b02e42d480b9021a111c3028075088a1594abc91aa888b043405c84470c0a181c78b85290b2a169c2b2890712321c24222874106f223d492988f8888b246438488d901ce01d403980711ed6473486e916f08fe11ec2224f6b8e12128c39488b9116e220491694c90c521a9c4884f1780ea15943d84879a24a128c89047b1a25e128c8984447888e1594899444780ea111c2b291ce888f039c294807300e216542d485a70aca241c46c891921be111c8b844458ada1112324c2bb232914a62b2807500e214a425195aa8a5321e430290df031a44ca231d1ab0c0a46b205cc10d0f6201c4aa98a5f0c9202e452b847f0e0e28bc39488b91102118c25184a10a52166cac1890c8a5312740388565034224342948879a1ba0634898452981a60304013801b0a8e4e8c341837914a6263c0ab860f20e218b2231c7b12aa6297c05c8a570e0e1ca4460877311721fe432488e5021a127406980c100e601bc23181a1121a064c0cb8529093e21e47bb854727460de44c792f3139521e624f847d08f2554c24e864710f2013c78b822b03d6034c060806f1f6e151c3718f8d01da4efa78bc49d00de54fcad84529aaa6297c52b87070e5222dc8f495c50c8e1d1453144638f6202e452b8649021a1274039806f1ee2191c7cd953f1f2e127cae340b9821a15943d8810d0c923c5c24e80d3018201bc05c8f91093e56ec7cb40b98f6204343248f172aa6297c472849d00e201bc0d0890d0172571479a84631f4e13c433d8a5b0a521cbc4608773032e07ac33b959c9e430de43a0446381a60304add40b9aaa604340d087b1121a192478b8a5f0cf61cbc4608773032e19dc52f8a5b0e5e22fc3b880d3018212742a3843d093e23940378a5308c60ad436a80b91ed53c5e2b284a10946127406980c100ea01c433d8547270643740d0890d031a5702324cf21021a19243d8955314be01d403980711e2e06842cd814d22c2431c8908a2f131e1c24394838f11213c5e83b8a530d06243424e80d30182151c8408f1714b541de486849d01a6030403a807120ee151c84084a52b55420603a807121c6063489b5077aaa6297c33d8a570e0e183c39488b91102544450b507184ae25ae1f7896a9e4319243d8807500de3e9478e8a5308c2285a78ec07500de127406980c10d06151c52d8fad1e2f148450b46498aca04321c7c8b90ff248ca086c7b1093a01d4015801b021a0e3c83d956d0c92299650b84730a421a0c52d4649821a01d40378f1b071e41ec038903320920634ab6849d0056006c23985a9120a14843418916871f01d4086907d0c0a0e3a11bc075207e41240ee82371f9d0e3e3d8810d0a2e127406980c10a8e19ec52b955314be1c1c39488bf116e211491684a708ba159c2a58555249a28ba086c10d0f6212741c7955f094601c481a906b0c9224340c6904a8c93)))) (q (q (ReplayFast.packedGroup 6 0x3c9c2b78f0d0342414430484fd093a16743a082b50e6e1114a5a8f0a8b3b173c39f859c8f1b127c0378f5c8a53043403c956a821b3c4403c82370172127403a806f03de043478a8f931f2213f424f843d1f2e14a43c68eff015e3e2c0ed83eb20e51e36032808d01c21e6a294c06f00ea3e4c0388f310ade13f406980d1107a122c31f86471e023e6a086cf1100f208dc05c849d01a201d40378065005204347d28f1b03421ce45338f03009214a41bc908120e60aec0e0896f1f0e0b441c4878d1efd14a653385cf0a5201bc03a8f031f4a182c7d6873b0eae1d4c27382b5057628844f083031f0e0c744b14a67834201bc03a80711e6e173c06880cf0e6e02bc3058fad0eae13cc07782b505763da47c3822b1f523c5a057c609015e1d0239bd0811f1502be39d80d3018202bc2a1410d8172173c11b80790e6e1cec3058f11021a12742944737817208dc03c8f11021a1d0430488e30ade1cda471c07100de3cd424f8f388e6f165411b807901723c4408687410ea61d5c39b8a39146e278c382872d117e1dc44714a3580de55b478f48e3946a238c05c84fd03de01e40328a671422068429089070d9e085c1c54f09a92e1b3a780c6d90d91167606980c10e76167430541d7893a034c060807100de3cd424f859d1e710436068807100de0194014810d1e6a3c240d0837920e61ce415a90810382076c4b78f2905760b447798389009e3cbc3c68f2c821b0ad42b785cf0e7a182c27e81ef0182006ca61873903ae0aec068806f00523c4c7b18efd034242044b282d10219075e39e873f00de03b42228f0b1e323c047b381a11e42011c0eb4f0b819e01bc0328027087a25941f783eb20e606e47878ef11e1608ac027808d294255eca5d49658b2a2592788c079046e02e424e807500e601c40378f751ee23cac7888f730ade068424f8f770a52420415a85951f160aec4b284451edd14a606980c10b3901e624e80d3018201d4039807100f23c8c252852922c2415c8589173221e06342ce81a100e601d484082b51f160aec4799141201a0b6c8ad45299e46010c03c80b9019e01d4038852920b241742fc860920c6039c0f7903320d2431c3a0906f20e60faca8f8f8b20a643dc0e2901aa0e7009c00d85a902ad41be0388075218e039c0e09052a067039c30480d1019e01d4038907320661d040c6907508424184837507591224d241c4840b20dd41ce39c80d1004e006c01481a10e820de484081571f160aec0e0896f05a20e2485d506381a201d40328027003600a4824912103421ce43a083792102055c7c582bb038225bc800911b05a20e243c69114a0bb034c82c80c128f941662948f23094a01e411b80b90b9e127406880cf00ea01c48d9907b21c606840fc8739056a0aec8cb90590b6e158482e85930c7a1c7c391868f1eda104c89b91c720c30e34448505981d201c403a90e301a2033c89b860b031a22443ab93490712104c8e35053831a1766968807c8a533c8c2528079093a414c2ec80750a5241ea829cf23094a08dc24e80d3018201d422393829f4f1de403e45d98e72068479184a500f202e424e80d301820aec223873b0b9e01d4038806521c6465c89b860b03f206342db88d9121a15a48e785d91235029616d80a49e4701e411b80b900ea469c8398f231f4e44bc03a91a70e72473483981a100e2436c2e7818d1232182c3ab8753057623ec48d8917232240d63668419081d3e9e03a91cd034201c486d87b10bfe06344864f23846e01e403a807121b644bc0c68517234e41cc0d084a70e72237642289190dbb22fc39746318576464a2cfc37907ad01e625184a1046e02e424e80d3018201c42cf8f2300f2241caa2856f26b6437203cc49d017208dc25084a311ba3c8c318873909fa034c060807300e201ec03c90dd215e150c37086d90dba4e8c05790e1212e0de47f3864703de3e9c1eb50318712232203cc07b0b3e127431887390946128405c84fd046e01cc0fc856f031a238c51b82b5057640c48b7914f232608ac03c503181a6030403980650a861b64886838b226918c6250823700e24314a3686309e47127405c82370942128c46e8187034218c246ec071206215bc46e46318b3e128c25082370172127406980c100ea01c49c190c50a8649c437191848b3f128c25082370172127406980c100ea15a446e86310342167c2a0938291bb13f406980c100e2019483a90310a861b840fc86e3015e411c8308fcd031a02348e746318172173c2b484a3094213f411b849d00ea01cc0388631235643748b7873903f215842c9872322620194073818d11b2246446e9195123501e603c8479119918c606980c10b2a150211bc49d0aca08dc99880b901a60304038806f0c62061c2d4859b0a823c8c7848f0d21be3c7a791c071094640d493895b28c634cc439c849d0056006c2b28473017208dc27e80d3018201cc03880650c623c8c25186830a8640d482c81f90ade238c51b8907146a1cbc03d88bf071627e2791d3310e72127431885b700de159411b80b90b9e01c4784856f14ce1d4c8a8860a94cf284424e80d3018201bc2a18a350a423c7a318c01b093a00ac23986370c764cc439c806f0aca157c11b80b90b9e034c06880c100ea01c42ca85930a821c7c391863107ae10ac34186c920a63c7c7898f2320f21b34533505389fa) (q (ReplayFast.packedGroup 6 0x33c80493230ef21e9c78b88932b4240aa786c0e7007e01f40e68f0c8f4b127425084a3007e040c03a80730f6244443d29005056a3c7488247a58f4a0ad488247a580e6444401f87a49e3b08ac04680df26461de478dd28b297e11e4143479f8b921e7a231c079025255542314f138b2a16a4483446388c601bc7898f97015e13c403c80711e62040c0398f71025203440678065034a3d4c46c81eb01de258c78d87ab2812226c7c783890f2e1f149c082249e3701bc0388f3103d601949594f13893a034c06085410b2a01bc03884631e6202bc03c8129034a241c2b786051f313c2e35580d30182006c2a0854329865132231c46301ce03a488b849d01a6030478586e30a853c2e24e8075015e128c9c1846301be407c03c80712196040c0399165007e0ac48a487a584560304015801b08e64a4c785862505a61e943e7825e88c701e401f807d1e26118a78cc56f120d3c4e789806f00f204a403881a511b21de43d380af0946019489290cb03d6040c425c84b02d53c4e24e80d301821aac2a0877f0f8a01e403885f90c1218143a08f13212643340f7821f039a070c7f18a35210d3c4e0378079025201c40d288d90ef21e9c05781031e26449c78bc1f90ade05aa789c07902061de43d380af00ca224c0f5884b88f621f2231c7790f4e02bc25184a100f201c486281031096118c88f856f1125212e05784a100e6457c25191ab0ef2212c24e80d3018201d403785472a7e1b2ca8284ff0c8e1ae23d4c1030f3f1e7c3d44f118ef649dc7854f0f8b7206c2785c0c100364e249464f0385b608ac948896f082e1e243e587d529660a141b1838907ad25be16d80a0921323bc2e289088b3f0c7420f40af80ea25bc89080af0576446a086c0c100364a4a057c07900ea25bc05780cf004e3c0c0e0859f00f202bc4b7810d1e0701d40389099020604a4ad48073270e443a4b7c079015e00fc03a807300e2063c4b78f0b1e063c3c0f581ed218e42c487190bf12c64b143bc877b0e724a2c93b81350026041c14294db14be16a448c4f0f815e01e40c7803f00ea01cc0388f0f22e6438c8cb810325513c3e0578079031e039c01f89630bb13c0e78580af01ce01e401f807500e23c3c4b182bb1e06431a4b1c5f912c53c3e785896f015e01e4038807521c6040c0c780e726e93c36081818f26f53c2e03c81cd038201d4060807100363c2c9468fe89e17070403c81cd00ea0304039801b1e164a348064f0b83d601e40e08027015e3c2c0e6818f01ce01d48a99349295a4092785c1c100ea030400d928d1fed3c0e0f5905290c71c2443185729e03258c49d4eff8f0e0282533c1eb01ce414a51ac0cf004e07640dc496f92de07ac038807503de439430290ec92df127406980c10a8202bc03c818f01ce00fc4b7937d0f8525be2fc80af00f2063c07380cf00ea009c10f81c1021a167e0dc8ff68a3718243a0410d8382454a057c07500de01e424e80c100e2006c7c98f37020604347ac818903d605ac3d587c30a36167c7d6896f01c23c0ca6180ae92df17e4037807500e23cdc0f58189043e25bc0e680af1e05167e2fc806f00ea01c479b81eb020606240b587ab0f86030400d80ef0b3d146e037807500e23cdc03c810d1eb207ac081818902d61eac3e1849d2abe3eb40778963043e07040e6851b1e05258e2ff896c8a3703bc037807500e23cdc0f58103031205ac3d787f5241a019428d8f7f146a149428e88e50f2d146e077806f00ea01c479b81eb020606240b587ab0f86033c0138091106e146c4b1821e946b030400d80ab05a601d403782e71f0e03b41924a21839a038405149e1826a1cde3d087b8821b01bc03a807900e23cdc08681891eb104364f0806f00ea043439b86071f5e246c2ef89088e6f01e403780751f2604342fc8f590e6e3eb4077896f0e82241429086a5122d27862d4810c92df01bc03a80711e6e07ac08180731eea0344067806512de087c3e187ab113650241c48f4f1f3d25be067807500de009c0e0896383863d12473c1cd27791cde24e80d301821cdc2a1478d808a03849da473780f201bc03a80711e6e04347ac85f900e63dd47c986e31f0e1cdc1c4838d1f3e4a749d1473780de01d40388f370182019400d818903d603b444d87ab0f86167e10f81c1039a4a34781438b8df6159a086d0ed00de01d47d68079021a3d641c585ff00e601d40378f7500e23cdc7c980d1019e0f141e9841313560e347cf438b80ea01bc2b480d3019e17d47d7410d8ad201bc03a80711e6e12742db95532abe3eb47ac81890bfe243203cc49d01a60304086854100f108de2db80b98aaa159a03cc079046e01d403780b91f263e4424f8f96817308dc03c8a35021a02e42e7849d00ea01c4037806503421ce42db90510ac216742c9871f0e46167c1c58fb11f4a3eb428080ef0bfe239452b8a631e3a1acc52984610ed50e2e11b8079146a068439c849d0172173c03a8071021a16dc2b085930e3e1c8c2cf859d0ad24144039806f09fa238c1c5849f0bfe3dcc7d5864714ad0e2e039806f00ca3ddc7db864714ae245453488e704320e2a2cfc0d301a21b2435286d71eda167c3a0459d80ea01bc7ab8f5d093e3d62294c49f1eed11167c2849f1f11043603c8237017201d40378f11021a14a47ac806f1eae01bc22282bb1ea1111603780710f1a) (ReplayFast.packedGroup 6 0x127406880cf00e601c412a80b505da063c0f681ef21b242d415a8421081642a41c493ea85db02d403880d1019e01cc0139097211e427c785873905760ad40fa81fb1fb242448469085212a108420581b9071207049f581871e050956250803f0c0a01c424e807300ca095484b908f213e3c2c15d84fd1fb2424404680df0f2621f43c387c90ef201f415a908d04560b6c4b7812f04b90956250849d031e0bb406080710036530c12a8fe685db063c073803f0bf207342ec41d7805201c40378445015e075c28d852910963bcc038806f088a00a405784630c0a3cec82884fd1e4e01e402280e1039a01bc038806505763cbc3c9878712de0ad479441d7893a1cfc35581d680531114057849d0056006c2a4958f00e2111403785711e72118c057873900f216a415d8f2f01e201cc79584f1019e009c15a8f29045618c43a0802905da48441f783eb03720f5c7938f250b2a0e240e181e9119211fc49942ed888a15c4057807100de3ce4231873900f216a415d8f2f00e63cac15a8f29045618c43a08029009603c42788065021a3bcc16d897111e6184c4b2402981a201c40378029012202347968ef305da0b42318c0f109e201bc03880731e561d4c3ab86071e4e3cec82886310c7e233447588df11d240d4476463180de01c40398f2b01a6034436493bf1e79184e23f84770e12233414387290fa622dc460875f245a1dcc084819503de15d22b8c0af088a01c423180790252128c39c909d2a92039c2d48445015e01c42518463123215c42cec2bb218115c646c844500e202bc2518073216601e401f846300ca4b143bc82b52516429c11593eb050e1c2c23c86450e521d6c45c8109020e22ba2a4c07111c6128425190dc888b02bc03a85490ae2128422287b108c602bc2b884a109461524222807322de01e40c580651e3a18c2222c44500f215c40c580af0a9204a424e859d0172184a2cec44500f215c40c588d9015e128401f85490206118c24e807300ca17e4302859d01ce19cc8b88f1d1e461922339c0790ae2062c057856f1e251676032913303f213f42b782bb239e44622b8c079015e118c22285490ae2062433985950b3a034c037802b0c0a3d7c2b78a2d2b223cfc2df84dd1eb519ce39c849d0ce616da2b8c549088a02bc03c849d0ae2184c339c1290171184e3e685b68ae3111423185710e7224622b8c4450a9202bc03c8129093a01d40398595120e55142b785710ace1ca437b86fb116e19c48f486b10e8a246a2a4c44508c601e422e86730e7215240c489192b86118c39c844500f215240c481eb0206127401f80e70c261e7c2db46138a92039c03c803f08c61ce422281891232236422e8103015e127403285951e26551423b85710e5222e4440807d0cee1de4488875b0c2618a23cfc569290d15262318739088a01e405786730fe211742a488dd0959152603c80af08c619cc3f8849d007e1e942a482558b2a09522a4c079015e118c22286730fe21ce43cf854911b51e7e081890d0c061e7c78b47f1893a040c09480d3018201bc0c58f5d0d563c2c15d8ef71ea252d42a0806f00e63d34046851b0c0a55640fc84fd0ade4b341c4929d071a3d523e6cf192aa51f1e92d87448ce7127422280af00f200ac00d87c70312258c48684730b2a2414aa285210ce6245a3e5c04511cd1f1e05784a3093a111403c810308c601bc50b8ef70e720aec7a880f100de01cc7a680c10056006c2399293251a189431d82d303823d2c025822b04be1f1c3e687cb25161e8c3f8828502720c8c1c48363082e0f5a50bc0af00f2040c2318045093a00ac00d84730c4a0234251807300de3d3431d82bb1e963d4411582db04be3c6c3e3496d87f6232a222c5a90889073e0e7821e888b166c22245278ede1cba222c0af00f2118c7868f211e0a13c40c3810300de11147ad8093142e25b429381f90ade20da50bcf0d015e01bc06980cf145e15bcac3444580f202bc2318f0d088a3c84782849d0056006c4b18a2f08fe295c50b852108e619cc52d4a17815e01e42318f0d1e423c144b18a169e0b127478f8f049e8718142f74f0580de3d74782806f1f6613dc049818702063bd42b4856f1f6a16a4ac64f2181a600ac26e4ef583d603b441b44459e421112425c08f011a024406880cf00de009c01485291dea3bec16883ef037114a6060801b298511160578f0d00de3d1422284630b3a03b40f5818700f2040c0328f430a52258c112884b07a6237a294c5290b3a03b40f581870206033c03780271e9e50243d587c3043a07040e181b91e8d3d3e037859d030e3e841e981eb0206019446f884b1ece08727a1c06f1e1a3d14057844508c6167420c841701da07ac0c38079019e009c7a7849f12c63e747b4821f0382070c0dc8f429ed307ac081806f00ca1f0c42587ab0122023c44d8f7d1e860e24a344f4f8b3a10640378f4f1f413d9e03780270382070ca568f469e9f105c06880cf078a102a425c7c30f7e1eac4254f458576118a294c07300de14a47b9464983d6040c32487ab0f86087c0e682bb20293c8e0738f0b269e192678b86489e1b3c34790c49d1e3f16a4aaf4f11811a024c8074f0d815e01e401f8463030e16a43d280e71e1a01f401f81031e213c760f580e702064b143bc877d0f4e4a2c449847f08f6509a786c2b502063c3407384a301a6))) (q (ReplayFast.packedGroup 6 0xc743b742ed8e220bb2a60c3450e160e42a5dc647119952de28685f4a96b00a447f54b38e0a1c2c3838d5ca94f05fc1d654a18c32099431e54878052560294ed29d0acd520ea418cdd0ba23342a41c5d70baa331aa36c3ad0e4949fea36927ea8fb4a4c0f2546d8b8e170465c54618c32092aa2dc72d28af1c2c3848d08a89f14948ef54278b8e1704696541b863a106aa03c5c31d714fce384870b1a754f5e22d8038a4f304d493c821ea77f1c1492853bd856218f29dac5c71cbd4eae0a381e4a493152c3789248a74f553c3a349f9917e14844fc53898bbe568a9c3d499248d4e0e35986cea6fb144c2494f098a4a3c24923537b85aa1b429bac5d70c2549269248566a6b731742e18c4ca6ab35042e18d2ea69f564c44191dea69311fc78e52238a4a1c3435985d724454d0e12b870525dd4cc60b183d521994c2e18e8257274d4c16829836ca5df491c8f888b90dde566a971c5c70b8239ba968c3fb25d94aa62e48c40a543336c2e18cc29cff4a842e185c11cfd4a8675d85c71ce94a760a385b6a5131c8430f87009d4f177c2ea8ea6a4ff32ec2e18cd299bf33542e08cdea4e3496c2e092698b8e39da92ec5c71a71496e74085c31d79493e9278de30b8637f2927c5c10b8e378291bce790b863ad291ac06108e548162d48b00a3e7171c5ec51ef8e0a1c1c74651cd86960da28cbc71f0e0146568ca8bb90b8e2f728cac5cb0b9239fa8c9c0ed1e9146461fd91e51fd622dc2fe9171a3d249028a9d1530b8e17245d9515ba2b6378c2e58b8ea2b7171c2e48b88a2a739e42e58bd6a2a3454474085cb17bd45462e385c917753b4e76985c71d11453e8a78cbb0b962d3a8a7c5c7228317245a54b51997a172c5a8513780c644d602f85668edf1dbc39551318d620c64373512f868a572288ccc1318b6058c553510588fe4414396511590d622da882c8bf110a192a876c60f0e0e47c2870c33b0861437ea75836ca1bb1c841d950db84ae41be83791e4a183095c85dc34506cd116622b8458a167095c1b650a98052268a853c2970ce1422e280926aa1070c6417d508180464a3283dc62920f347bc92350758e1237ea839d34311ad41be1a292ee93ef10643a189f6a0c71c64338505d842a083c58850598e3e19c27a3c3e71e8d2e8e0d58ba2a0af3dbc3965053a49e1cba56dcadb1721414606b8412a06b083c7f550339e8a2042815c3bf075940961f39436a02b0fd4a4a500f8052283a806c0291419277601489dca01308547f5c3fb29290b9e17582e705813f9e0ff84109f6f069ca174fb58066202a7d9c74f0e813ec6986872c9f5b1c441fd87469f5748d49d64fa987f2491c91893ac9f4b4b8c9794f8d9efe3e2e7a288d09f1348dc3a34f878d66103a7c2d2ef0e5d3dfe38686b30e893df664b83fb18ed3dbeadb88b89ed315743804f678bbe3a8a7adc5df11953d4697d872a9e9f1d4c3054f4b87f21d1a7a3c33106053d1645d92469e7f1acca554f3d8052260a79cc331085d2b6e1088ada9e5f00a44964f2d87fe4b8498087469e531bc41b44f258e2249723e0c0e10f813c8e10294069e4307cc9444f1f83e649a20ebc0ed03ad1f2e07087ca9e3b1c34a644f1b81d654f278cc08d26093c4e03594b69e1b141ca6048a783f2229a45ec0eb117919ce04a8672814b011c05241b583ea06d2785c0e527553c1607e94a69e0703949eb4f01831e4c2a456c0ef115917a60fd85e8913b063c44e44d589de1352294c2010a513bde1f6945a944301145104ef38eaa5612532c20326a928d608e9538942f0f94a2b4a1387f649024eac0f7298526c61e4944e932303dc9f9489b80d2226a4c3c6a7136125be100854892d70c3c90e496587d654020a2c1452a25258e18691f2922317042e38a12920b016c13f48f391ce274a474c6470eb9239e0478091285d238e288857f2845237e4c885c7130d1e563ca80030022504246ec87d0022120a46dc18d2691212e36a94970e5d2066074875c8fe31bfc1d947cda4fe01fa3e3c0f701611ec616a92a08ebb506c3ae47a58a2a081c2f9479f84660a2a355c7130e121c3c776467380de03cc902464983361334a9946318c3e00e2309c7050f8d176622493a88b3b1d5437344d5887e137c26a45718cb254ba2a4c125101514a628685f288f30fac4ea446387de111e3a98f8c888b00fca4142ed8d661d1c468880511160e44377864c84ab183ca3186b328c1043602b84c9011102be383860f2a321caa03cc647050d00a6038806f088a02bc01480791e4e01c424e80d30182128c2a0909c80f300a42228463015e01e4086849d031e039c251803f00e2034c06080730056006c2a08549216611cc312863b0576429c860822b26461dec3c387c903ae097c40c8fea821b01bc2228071021a00a405782550a923ce44b1849d0056006c5324255893a034c060955c821b118c014807100de11140578079093a034c06082551e4e04342a08f38821b01bc222807108c601e44b182b51e520aec79782ed1de628d40868f2507de070c49d42ed92c601e40e682db12d63c0212ac071025200fc25190ed056a429c84e954901ce4c8c3bc877b0f0e1674945807100e642cc115828708f2075c7f58a352116023c08294be83af07344b74029888a118c0578079093a00a40eb82550c12034c06084470e810956250803f0c0a) (q (ReplayFast.packedGroup 6 0x279e0148a0513ce19fc52b4577acfe297c3848729116e48b445f88850052281403a8071218e15dc15d84cb0d161bb485f90e314b61b3432549e793562434b3f8a5f0e121ca445b922d11721fe4117807500e201bc531902d0776263c4f38f37213215dc0c78f2893cf26acb3f8a5f045e298c81683bf13ce191c20783f9139540b603a807300e2431c1d686472c7d3cae45c845d2cd508be0398071215608bcb3f8a5f0e120f141e789ab29ae263a117c07100e608bc855493b898a159a117c07100e615a4b3f8a5f121a16dc24e806f1e561c24117818f211d08be0398071121a01d4858806f1e5640b42b290af087a010c117898f0792054c4f3893b041e423a117c90d00e201bc0398f2b2cfe297c472806529ae26ac1df89e7211e415c9288217045e0d2ca3dd47b0101535e1a294d7072959fe01485ab140959f61a683f5072159ee3808561070959e618c8430acef1abc1c5863c8fb308ac3ec955a84ab1c3412a41d7808a075a78dc4f11e3510160f98404ace70624b3956518d4a5942aebc3e52bad59d63ab860a8ce7081c33940a581c60292782c4b71e0955ee034957aa9cf024ca73529780d24a5a91ec1e9247910de0f68436a81b0c2ca0653e389de4f8a3b0c08f0ec13e060348f80a533191c94c8078ace707acb195671894a010c03f566f8fae1dfc03e8007050d50460c68f1b094648344498015000a5042ac5c08f2b1559b60298088acd72204317545987d65162b34c3eb0e81599e1a39665825e4942b31c5d52481598634e89630ce14e9e1fc93a6ac435864b10565f82e20eca3fdc34707f21feab2ec6f70df2049a3c5c0e30f15596e1fc8c8487631bf437a83b0acb31864132828f0495592e3db877a8cd719ac380562f87d20792b0ac3f9155d583e1038410aadf11c4b0a4ebb86be202a753cea72c1e3aeaaa7d62f1c413ab6391954e8d571aac756413d87da07940f0813d2c9555a61ab94769f130fe47c492ea8d871b0cb2186e69e2b55a47a9956f1e29595e16a841aacab11ac2ab8566aca7594c6d385c31b1d594e2e085c71b19307e60c85c7183d5946360869cac9f0b549d6564d985a171c6184f698e3e3da2b25c09700713ed67da82d0ac6f026cb1b564987f60fe4600564787f20f72b22c5070be9590e182830b0d39590618282d0ab07030cac1563f87e6103ab1ec1fd02fd58ee8c1901705b6450a785c0491e1558e60fe811d02f958de2258038ac6b0364168481b8d7621d440d5633820605aa11cc5670b2a1bdc37f855923c616a411c963187660ebc101817eabe31854af8556daa2a5884ab647fb8ff60d9aae6c0c32b9916f640788af0b7a0f720dbc1b703bd512e388944aac5f372c1fa8d62ac5b0fe420e551586ae545296fd2df075921e643c8f52a65f42ec997944aa9ab1c14a6a9246ac231c84b0c8700ac035804b08562b87f233c2b14c03f00fd589e224961aac4b0eccb11c1210e0158863918f68ac3f1a8436182d0ac3b04f401c561b86b20d6c01c561587da11acb0a561986ba5862af9c07301a257ca1cbc3970e0157c6af8869cac330d7c01c56178a0e15028e7c06b239d58560a9960cac27459c7cc90cd1122449ab08cd7507fe3452b07c5d71d394fae07593eaac1b543c1c283590071293e5318a4f0ba228e2926c7230aba0d7c3804ed58a9a177c926474b8e9652ac76285d51da94966391925882ef05dc1d655ff9b123714aff91d31b4933d61fc83fb19e9582e29091d2ac130fe41ed560787ea2b42581cb031616177c5825605961e2c262e88b088f2b01b43ca56038e4a1c02b00c3fb07f23402a28c17b28a1396e72d851f1d2157fe6c48d990a423722afecd6b0bbe35a2afdc71d2bf1046e08c811b0e0134f63828d3cabf30d7c1d755f790160772a71d4e3248d57c630a86a90d42143c1f7827105f61b6caf84f1f84663c7aafac3f91e7d57ce03880cf08220eb2756c7071d5957c61f782fb0cee47faaf7c6a9242157b61fd840ea0e341c41b355eb9956170c65355e98e0a1c2c6b055e7a8e6077a977c25725dd57962e18cc0abc703dca00476b8d9a1daa586cb0d0b862bfaaf0c0c50186104aaefc24d0581577604482c0abb7112424b52298bbe48a2aecd4b30e51575e1e494429f0b095c36ecf850dde1b72aeac3fb083548a62a69228aba711740574ceba5fa14ba638cc7104ae33aa69ec70f0e2234f2ae8d54d0e8d573e4268854ab9b031c2fb55cb8b9e3d3aae4c5c12b35571e2e38d2cab8b4a4c0f055c38e3e1c04318c61d0c614a2694480388dbb1b7431550e18eaa43827c5cf8b25d953f6a7e88b6ab830c748ef8601083d56fe1318273007156ee8f8824d24311ece1a287110f6556e61e99442ab6b156c30e91969d0f170c74355b3a5fa14aaad8c8290f091b7643b86dca25f1c2c89754f5a9ea227aad5c79710da1792ad4c5df1cc156966a083fb1d79561e12b9586ab43069c0ef4887908e221aacec1530701566e2e38c4aab2717542eb8e9a960717542eb8b02ab230c748ef958dab0a106aac3c345143d56163b88824ab07035c2a0556d8ab647e2ab5c21b1539557e09081809def0f3c77b555d87963bdaaa7c55b0e0155162eb8f7eaa7f01740f1553d8e1a38e2a9cc31d0da1547e18d8796aa331acc368551383de464aa80c73b087153ae9c1949724ad53261a28392a987) (ReplayFast.packedGroup 6 0x1bc2eb8613126a42d48898f791136416a49ac07500e2191c7dc913921ca41f444dc0e7113600fc3e646038b6a23ac399822f23ce22dc8f48345126a4b44301821890f701d4039807122ea42d4320856d10d1180e1e98a42843316d411788eb0bae479c45b91e900521c9c06980cf0bea01d4038806f0b6e086433f89151efe1a2c48b4219a3ce22dc2eb8613118221ec3b988010e12058c1ca8f3b21ca438c27f875d1e5208643014935a92e08ba399c22f23ce22dc8f480d3019e17d449a8733292d24d611780d3019e17d4a4b91e7116e47a4014807500e601c42eb92ed236a459c1f990e3075a23b6b1f89ae8e6701cc2eb873325d923ae508822e8b6b16d44768a368b6b23ac2da80d3019e17d411788ed140a23ee038955911f641340c6903691f7062c0c7909e91db293caa948eb845e23ac4e18a0491d716d40c38129073608bc03a807300e2554c53a899b0e1e23ac4da89d725e61fdc8f492ed0e8a0fcc1fc86b1076e27cc37e867114d23dfc53886a51ed923ae4cd834502c6294c3ecc70f245e4bb22dac7d911da08bcaa985b514bd1f66117891914b6554a399d0b122cd12062e4822e88275534b16439b890224d41cd873311f6034c2b480cf0bea554c209822f00ea44e410d88ed1231120649a839b0e6623ec0698569019e17d4aa98413045e01cc80684810b5a246410d911289030e6c3999553201a16b449a839b0e6623ec0698569019e17d4aa98a750826266c475822f00e201bc032891904363d7c84f91270316298c0b1815d07ae413446787210aca1fe4534913306da120402187d891f70e6c399955311f51cce1cd822f0e6623ec38d89c38052295a47dca370b2e4032399c39b045e15a43998a0491db16b48064733845e15a449a839b082600a451785b50e3a08bc2eb89b70ad201c452d821b02c61ccc8494413845e27ccaa9871b13ea175c4f1439b926a104c4ee839b0b2e278a1cdc93508260e6c11785d713e9104e117839b0bfa08bc381872d1186209c20e85c7082623b44d2872311f628e2476c22f0736175c5154413873608bc20985fb0e061cb44618827083a00a437b8389068a0fd492881290ace26f439389350b5a0f5c25f912488270e6c1178727126a23b479e84131339262e1a6951c882725dc11780d1019e175c1fd84131316168c47a83d704364472476c723205a262a1cdc8ed045e24d406980cf138615a485785f513ca0e24381872d1186209c039807100de4c1420e9613073645ac7d1889121b14c16039807107e60f141d650af805223b485785ad134542be85787030e5a22dc8f4802911da284c2d68a0ea533040c2a88574a15f23b449a8a438b5a27724e1c8ed126a535c4e185a313b9270e4e188ed29ae1c0c39688b723d200a452185a31345290e50985a3141d270e49a87231472278c46588fb87f2270a476c22f126a1c0c06980cf00ea01cc03788ed11f600a452190af0e46278c2fa89aaa15f290c4768935119600a439383d7215e4a642cb954aa533160489350af93c60fec4d34a45a19a55847cc4a4391da23ec49a8703045e00a406980cf0ad217d403a807300de26ac4f2c5c113c926ae309821b222644e47af8fb109fe438c40c48fb91da24d447d88cb07f223e2476c727126a23b451c83d71356555448d49ab82521c0c39688b90ff226ac4ce4a398e4628e2476c935019e08bc38180d300ea01cc038806f0ad2290c3908a6d13ea17d44ce88ed1236086c014909f222644e47af8fb102ba12040c580e9215e4c12521c569126a033c393822f01a60f5c4fa85f51236086c8934a0da34a191c8ce49d989fe08ac94c4935845e24d4a4b49aba5e6276249ac9ab045e283449a85c1005219fc50149358b92184c2e08a43126a1acc1f48a452cd71d54a16563f8cfe268aa7ec147034924be2e485c7125d3ee603a806f1f5e191c7dc54d7805216b44ff54bf868a5992516c34707b926ae11789ab145928462e38a10a92f171c515547b8b922492a01c5ad1e7948663588612a1c7191c30950bfa9fa479a858c071071a4332816c5d71339298e38187490e8a0e3432389b50e4229a2527c22f145b293c2eb85d51459297e0148a2e94b7246c2eb8906941b26ac1178029141a554c52bc5ab145f27fc2eb8a0e941b26ac51783bf0052283433f872494a70ffc4eb4a2f805228344d58a37045e034c06880cf00e21a2c53885f514ea281486685ad1232058c4da872114d21b2435991c0940b29d42eb8a3693cf0fa40dc49cb934e175c4db49ab8052165cac0422f805228141178597145d263ea4b872a845f08bc5318a56921b15bc8b348e580e601c437e86f5076508be11789ab2cfe297c38480290e56281445c86871102294ca31824d121a23944c7490d81a2033c039807107760d5c1d6921908212396b3f8a5f0e5622e4440860f0c52117445b89cb0aef1fe41a3924910d108be11781630aee2432369c04328f515de01485ad140908be0148a050b5a279c117834d139508be5318a570aee120411786470c8a279c141967f121a297c384872911821dcc45f8771117222040148a05115e152c2a8902d217e239407486d30d16296a472c029140a239403290b0a17f00a450288e500ca3ca4858d0af28f6010c316868714a542be02094bf280540b60c9812912753ca607580ef0329298e014867f1409))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe422e9248a73b11742bb5369875e0ecc10196252a2e05fa9b0c02127414cee0749322a66b588401c532f8a2a1434a0a53298b4a11ca3f7c0e9045a010416a83230fde0972982c5ff04454bfe03380e90f2d4bbe20c9290a13f427c9915279820607ac93c522f87fe0d341ed50e78c3659427f8d22f21ce3fc2961c5cb0149490e1dd93e8a45f07347f8522b93ae2ca290cce1b1ae20ffc68848e989fe23a28f8c0df010147462828498a1d747741fa92429fff5534a864ff59fea07240e18ffe9feb3fd40e690eaa07f3f3c82481c5207d3fc67fd81c31fe1439e0e490e6931f263c36a437b87ca0dec21c5175808201fa8b5c7c50fe544ce0198156a227170c59c50e3821605aa86cc10b036142d6a6382d0a1631434a964a67807a299a227c44f08e542bea639226a13f4ca4191508983da4222257c4af0bb141f622184f7090941e601e807ea0b7030c06b85429ef3007c7bc504d806a007cac75037869a0f72816c34307b93ee610281828fbf08b416a87de9ef300d42394f6d88e600dc01a836108993ca65b185c316bd2f760c48fc8971f16a40864b8ba2c20e348ce483190621e3a5a7cbab174217545cf4b3b823a58f256bc1830302030c00f80889507142c228849a94eb0044538c017119908462eb821104360854541421195ae08445c54a6d94da383c5718211173129b65368bdf041e2c62536c21b042a2a42399c6a70e6529a628086be872b01a4035839494c754cc1604a5f8d5a4bfa52dc7ab0ec6153cb194a57822a0602529c2030305293e0a6838694870fa4adc4a3989de14b2517c06304fd28ae0a9946a942351743a448718bca06c43db8870927f1acca72493d8d66518c4eb888107e62284a8448838d9e220c3144939971e24e45178a1117ba1a245ed8bb10e761cfc5ec893f06321acc3538bd70c1e1b4445088810c52118449e493f87aa10c41f98f3f11a624fc3428bd6942324e43538b8f127228445eb8727145528be5c78939142219f4515867717ad28ae51586a9167528ae5ee92471172203c38292ef169e26bc5bd8b6507fe4b8446585b9179528465c7824d0c722f5c5088bd90cfa2f74382949d1762118433f8ba094231cfc39d8a2b17b628443448bdc9457183c38686b328c6275c44083f323e222845ee86d107aa59e2508d07928c528162f0879693e7102421749eb87e60a041d749cb8a424e0a4dbd3350e5126be1f289ae927f1acc3078877110a1dc43148f1d0d9e127c49ec68d174124e65c789b7117222fc45b88810ee247a449c867d07aa1d445ec868517ae1a245ed86b31e7e518c36883f3063210c41f389f292732dec49f8bd717ba24e42078683127a2f6a49cc93f17ae1a0c5ed8939127b1acc33b8bd892732e3c49f8bd7136e22e43fc83ff16ca272c5a792eb0d062f6c1a38bdd1f4a100445b91e9117e1dc449e89392b4627ac36789ab270d27ae40786cf270e13cc18f82d50f260f843db81051e1d272e1f28275135d24fe5c78bdd0e0a26dc45b91e9117e1dc44e58bdb127e2cec9778b4f079227ac3a386d107e60c6421749eb97ba1c144e58bdb16764bbc5a789eb079226dc45c880f0d621acc5ec861b0d3a2dec161896307b60fcc1ff8b6506ae1c841d749eb8dde0d0cadd493f971e272c5ed8bdd0e0a26dc45b880123d222e440787f9127e08bc1f3833113d63d1c17d82c3059a2dec502840f1e7e4eb43588bd9169e186ca0a83c928b24fa41c383430df20d6c5b28059072200e414084510ce128165c783f307fe2d944fac3bf085d27ae126826d13d5278e0fd89aa939726dc45c88810d1619ec5d08bd90c1e54445d849b7936e2f6c9238bdd0cfa0f54342868d17b22f5c5d0860f0d66272c18c82bd0da222844518881111618a478e845d08ea128424f95051f2e14248ff49cba48e2f7433e8bd90d0a2f5c307875107aa272c4f989e30c560f944448b7b169e1ffc97549f39676095c5a783e5087126de34489b693d72dec9758b4e93c719f41ea875117b210c41f989d70d122f6a4ebcf3f2586518a4e5c33107ce491c5ee83d513871d4421c49b7a48e2f721e0c3c1085d26ce1dc924a935f0ee49f449ab81e213cc936499d80c658da4ccc711265d2656388922f248125f6078936092f3019c99d4137a4ee04da4bbc0fb00de081c9b4493589ee110c241491f820a07a40d848ed85a2092434d48eb83f24e7246cc4cd01f6226e302961690f703dc281928d00461372399c6150d391bc618c95de8b6b01c403794fc873703a404042198e12494a0d0c39b045e01d403980710b6a23ac8f388b723d206844ce85d725da184c1f986b10b92247c10c8977076e1bf43388979132a0fe47bf897d1332180e1f4966a8433068411785b511d62674a0188f50bae479c45b922d04321bc491541a191d616d406980cf0bea08bc399860311b221ec0c381a1078a272c44d89b690f716d4475839b0e66180c46c822f23ce22dc8f4872701a6033c2fa85b7292e175c7bf887b0d1626ca46cc22f0e4e034c06785f511b20efc1e285b711da19fc53648ed80521c2403a807300de175c33f89eb1356245246cc02911d921ee8f388b7245a47a445c87f90e1201d403980710bae4bb430983f30d621adc1db834310f6191c7dc90e50ae6132c0fb855123a203ac46c818b06d1236646c929691374864014807300e2) (q (ReplayFast.packedGroup 6 0x39c26093791f9e5a0c7de808f2d4a3f0c03581e70f2d5a0e28084f91fae4d747e8537984463f2c0ff8fbd011e3efc07382071faa080c7dd94812e0e5a947e181e709fa15bc78b91cf241a3f1c3bf93232e11130624e84c1096e3f347e780430f9a3c5a111c2232dc94d7622885708447088cb868fbb1f7e039c0fe8fbd011e08147ea81e701ae030c20c9683044a17e49bc96a51f8601ac0f386cb0db24c6c7eb935d0fd95a0e111970d1f763efc07381fd1f7a023c1028fd52d4a3f0c03581e70f7e1f1443e966f09fa18fcb808fce84475c347dd8fbf01ce07f47de808f040a3f54b528fc300d6079c06b80c325723f5c2658fc90db2151c2fc96831f9e13f43cb87c505763f1c20c8222ae1f06347df570dad4a3f0cb85d0611f7d5c261588fc0ae0f080cb82cfbf031a3eeab81d6a51f86079c10282071f763f2c46dc8db1f7d5c0627c8fd12dff12d453756fd81d25beeb4d8ef08447071c11152b99f7e3f2495c82a91f854ae606b96f9031a3eec07381e700ce080c7e581fd1f7a023c3cc886f040a3f543a192b914d15a0e25c858728465a0c24952b98c7e191c95c8fceadf313fc28084f509f63f3c7ea8fd31fa212d4a0156f7831a5bd6b738ef0add303a4b7442a185423f22b79d6ed263d5bc6289849aaddf080c0c256ed80820a72b75c4ef087e135ab74c2a51f8d5b9e1538fc8adcb3f1c246c2bb1f910ed67eb86cd09ea03c431f80d90ad212341da8fbb00d207dcb5e8fc3061a3f14a6296e390de1ae2b70d1fd1fa15af60fb8069071a559c95992cd0faa004c1455567801a003cab352138d9a03c4189830f1f863f14b598fc12576484cb5e43b589220ed2b6fc30706123f0c7e58233071a54ae14587ad2a555b767eb84ff0a023f3cb6dc57f1fa9588e08f9622a5ef4bdc7e55381830e06340be8fbaa13f0b549c0909ead8315a42b796c0adb316347ea520189e64802b6bc4b51fa5216e299885b09ea3f4a42dc49d0bf214cc7e986cd0a62216c35c53d3a7a63f2214ecfc9053a3f02159c2b31f815b560098286ada718fc36d86c8ada301bc07c80daad9f128c3028fd2ad9b07040dc56cb83da21f2b64c09125655b1e27884ef09ea3f3c7e88fd70cb22a0ab62c5091e8551e62269478ad8708140bf549b89e201b407880c70a2a143c7ea8fd101263efc0f785ff10fa4acc42992b12936127c7e681a30219526e278852b126a526c2b7810d03363eeab60c1851f7525de27e89771fa95afe0758080ad7b0b54192439d873a3f22b5dc19b09855ae6035879b119a213c00b84d8a0ef024483b56b79f8a51a47de56b583ce07bc0f58fd51f76141c30285830be93e9e14488c92516000c7d356b3ad5e5ab2b58c01700f1068e0d18fc8ad5f03c425188e892ef13dc2788fd11fa6026c4bb56ad9de20ace1598fc890b721bc42d527d8006003c93e56abad3e3f22b53cfc701e2128c4748fc32d4e5aa614e8fc8ad4f3f1c25186cd09e203c47e0804101021e0c42e897d0b8e14c2b52c2a91f915a8e1019397a72e5a860ce8fc8ad3f3efc0f48fbd033a58e2b4ec0791f9d5a6e15f8fc8ad33191c21e84ff091527b64f68a2c8ca3195c3285697896615c2b4ac3ef014e0792b49c5c51cdd1d2e3a387050e955a465f285c51d855a3e35683352b75580692b9115214540e694981dc9fe33fc481c554fac025a3490c80af2a9d486690c8dc507ea3572b46cd571c2a0fd46df5601ac0216140578d6fad1a343c1ff8d6ead1b0fec1fc8cfa8b0b48641fd83f919f915ee2c2857b0e0130e6b248c03182a0ffc61c5649ac92304c1fa8c28ac0f5854b038ae2ac2b585455e568bac02553ab44d1e51aad4b3e68683ff1ad9428e307864e9fc3039c9674a9d953a170454f4fdb9fb60b6416a8fe09fb73f6c16b90a2ad0f16443805043ad0e3fc4821568788323fc482f5685aafe3e42b41c4530acd41feb41907f09c63f4ab41c4e709be3f42b40c0ed258d4d76280887c9473137c51c52fda6ba0c02296d2fd0a5959fe41b8f812cf300542415615ac2a2ac2831c61b20c559461fc83fb19f158fe07d966cac570fecb15553d9b4a34fc1fa8dfa96c334ac2e58b60a9db393c2e38e30a99b32b49798d7ea7671c3ca9e519795ca171c5744a3f9a32172c5ae4a1b8aaa465a50ac8272605262604d8099276524c68f2923123b904f604a80992999009601280950062007401794ed131204f4498498d931a286c2e08a14931b170c2e38a3e931326342e18988a6bb0074017935cac7b0fb40a994e89fff3ffc5095633812a02649b6535d866a09fa81fc03d26ba47c27fbd3c90d3d3d8e88e818d21853bf60c590649df73fdc81f4ef99df63d8c77c82d51df93d8e16b82d91ec553ce06580c9082150ae06680cb01360264a794f7b806200742394f6187ce50aa77dcefb1ec20b6c7bd5621806e00d41b056058d5a29626d3d6051b4e17245bc56058b8a17045bd55df8b923af2ae8c09901364ee2addc3eb04da0beaadcc3f92ba258b2ad1d4630c9a0934ac7c2810581558614b868eaab3040c0fc816a846b08ac11a8366aaa71bbc1b3551d81ee140c2a1493992722f7aa84c4f10a55541614c82c0a9fb03acb384b039606581458c40bd81e202f2a6bc6a90c361a72a4bc3c921c1420e1fa91dd08360b0c841545d8976124aa01c57f240d4fa608d8038a743) (ReplayFast.packedGroup 6 0x1fca2f4c1a3036a17a47e546638346047c09081b51f961a547e8863f0cc6225c7e746958d2a17a43804897805a009c0d1853301b603740da8fcb0cde3f0c08e8fbd09ee21b47ea9709011e23241c496a290db023c0fa884fa68a23223f9c61b09b25bc42218fce8bd30ea420a45338a665a6c77880e71f7d14ce0da8fcb0a663f241cc969e8a6713b43378fc300d604747de808f003e1e64959879b24ea4ac442782131fae14cc28585031f9e3f4c32396b109da031c242888f093a3bc40cd80888a6704747de808f09da19bc7e1806b0f36213c1098fd11fae13b4047806b0f36213c95992b10f3221bc4c385330b7e3f5428885071f9e3f4c32384430d72121429084d68a6713b401a801f09b2110c21f8fcf1f9a12c4239421389da144c28a850f1f9e3f542998fd0836b19bc7e1806b023a3ef404781f3042612cc0da84ed0a261454287879b1f9e3f547e8884f0a6716fc22184d8836b084c259811d1f7a07cc3378fc3011e048408f81a3036a18fc3318fcf0bd23f1429986991faa3f4427e85bf2d7117a611983d9257616463e9858fa57a0b2a299c6970a661c020dac035042606d4259811d1f7a19bc7e1811f024200b401381a301b6179c03581a30a661c0434b85e88a67163c2fb41b5842612cc08e8fbd011e07cc3378fc300d600d408f8121005a009c0d180db0bce1e6c4278533251e04047ea87f31fa216fc0da83d91f8a1a5c38084d908863f3c2c896f08fe73ef403586990bd33c7c7e245e78bce3f5427e84f91f9e3f44b7886952d0d179e0d185e71f9e13c47e985e909ee3f422f4c6c90a7a1a54380858f0be9179e2c696f08a67084c259811d1f7a07cc3378fc300d6023c090811f006a1e5c2f38fd50a6613c42778fcf1fa216343318a828a6700d408f8121042604747de81f3011e19bc7e1806b09661e5c0168027034613b42f38fd50fe61f5c7e9936b1f7e3f1c20c83270d9614cc7e784f71fa21b2431f92bb0d323f122f3c4f309fa3f3c299c6632dae54ba259c027005a068c06e970701b614247e94213823a3ef40f9866f1f860404013802d03463f5c25980dd2e0e036c7e985050a0e3f3c7ea86470e86084c44b8a6884275c1c7e985071faa140c7e885bf016e4a3c43681b10bce084c7df44b39fae04747de81f30cde3f0c035808f0a664cbc3cb92b310da4ac425985690bd23f3c3238a71091517a62b4811d1f7a16347ea85e90b7e5b82259c11d1f7a023c0f9866f1f8601ac997879b109e1e64437803520623f549f286471f9e2a0c24b94091fa212cc7e985bf09aa3f329f2c74314d140c6997803527ca3f3c7e49031033a3ee2818c66f1f86191c08e8fbd011e07cc818532f823e047428084ff09f63f547e78fd10b162a0a299cfd70cde3f0c035811d006a009c01681a32dd21bd438f932f09da140427a84ff1faa3f4c7e785f50a664ea2997c63f1fae3ef40f9808f00661e6443786bf0e863f54b76850d2a564cbab76c1a30bed5ba6090811f0c361c02337c39d0cdd5b9e15596a71de119be090811f00660a64b738fcf0ccf199c3378700adcf048408f8033053219947eb811d1f7a5c34b738ef12dd25bb40fa8fd50a0e3f4cb53c2a52d4d5bb633296e71de23f5c27f806d011e5c0cb76570dadea00b401381a301b60374090811f00660a643328fd709fe01b408e8fbd011e5c0cb8496edadda499ab84c1e91f7d5c0e0d1818703061c7c32a8700adef05a4b7b8fbeaa571a8c35482d08cd7128cb7d46658cca19aaa40c56928463f3a900c1ef2401502625b93a8a5bb15bc323952a913313d427f84fb1fa63f3c7e8809b11314ae627a92b29f031964a3847cd86164b723aecf810905088e93a879e83475bec0d1849d04463f4cb83875d1f9e5a947e180d7094a3f349f0942311c618fc32c85690b0e3f547eb8fbb26f24ae4b5e958b1f9607fc7de41a384463f4cb8381a309e63f543e697031de11f361118fd3034613bc7e884f31faa1d747e784bb2805068e3e68ef103461f34778875d1f9e12ec1118fd32e0e5204a0496a51f86079c061949f1e923f02a2ec023011150261118fd32e0e1d747e796a51f86035c049808f1fa23ef422881fd03fe3eec7e596bd0ad251723e6cfbf04463f4cb8396a51f865c240478003001a3ef40fe81ff1f763f2c0c687cd28115c261118fd32e0e5204b528fc303ce1e42b83c0eb2df55206b7d863f0eba3f3c0f380d72e0e125453784491fa23f340499480ae0f1d7425c8fcea903010c4bc475dad4a3f0c1118fd31f7e03bcb838ef1094613c43ae86471fae088c7e994811f763efc07781fd1f7a023c0f396a51f8601ac1028fd52e0e3bc425192010d96035c06a863f0d915c1eb528fc300d6088c7e994811f763efc07784f103fa3ef404781e725661f5495880c309a2066cb8380890712015c56b8fcd0ad25a0e24f93c4a903088c7e984f12d4a3f0c03581e71f7e03bcb41856f1faa081c1008fcb1f7a52041c6808f25664a5c3ea8187031a3bc42689707ad4a3f0c061949f09815c0615f8bdcad07088c7e98fbf09e203bca0896faa6f313f4b418fce8983556c7e04223adf65a947e1806b03ce088c7e5820303fe081cb838fbf1f763ef4a408fd501ce023c26093791f9e5a0cb80920d112615a42ec8fcd0086499ab80c2231f96081c7ea970704063eec0ff94811f7e))) (q (ReplayFast.packedGroup 6 0x3f5c0908fbb03e2023c0b48fcf0202009c01681a3259a15a42b78fd527965b14b4d80fe842710dcb7e85331fae5a947e181211f7607c404781691f9e01a4013802d0346163c3c99347109a15a42b78fd5042617a6ae680da8b1f05a47e781211f76009c01681a309da13c406d8fd301f65c2c7784437adfa14cc7eb96a51f8604847dd81691f9e068c18b83111f963f141c6843709fa13c47ea8fd30c0a4b6a299d6a51f8604847dd81f102d23f3c32384ff0a6617a47e396fd0cc60e342c78fca8bd314cc06c81691f9e5a947e1864702423eec0d1830506123f147e582332dbe0e3496e85690cc63f54b838f431fa514ce0b48fcf2d4a3f0c32381211f76068c2f485332dfa126c7e3866f871a4f4c7e5453382d23f3c27f96a51f86191c0908fbb03e2023c03487990f3649d441e86630cde3f1c29980791de2005c003848b02c6499a337c1211f765a947e18fc902d23f3c27f81f1011e01a43cc92750c8e0ab4a9a8fc08cc705a47e784ff02423eec0f8808f2d4a3f0c32388c88bd305a47e784ff2d4a3f0c32381211f7607c404783891192126e0b48fcf02423eec0808027005a068c06e970701b63f4c28385031faa229c7e8443782423eec047806907b210dc7df4169893605a43308fc282d304847dd81690bcf07ac7df458ba4fa1e420b4c58b093618fc0908fbb02d20e347e5858f02d20e242c8c1a30829163e184830f1f8e3f14b7e90768b175bec0908fbb2e1e162c05b80bb09da126c31f81211f76040401a8083093a124c2b4816b241a59bc7e1866d2df23f5a2c5c0bb02423eec08087790f4e05ac2b4858b2d8e3f4a2c5c03509da040405d81211f761de43d3816b0ad24fc22aecfcb290a3f1225ec1211f76009c01681a3279a03f47e59351071a3f0a24dc035093612e424a449b82423eec080801f018e13b4288850b0a0a3f547e88fd303f2024cb83849b106e061c25c80892e1e3bc224dc5051fa65c1c0908fbb00d213b42888fd503f2142c7e8809310fa1de40b480350ad2058c24b84b109763f34b388ef082d304847dd8101006a05a427685110a1614147ea8fd11fa607e40499707259a15a424d84b9092d126e0b485111faa04847dd84ed03f214147e997070a163f4404980690f3249d431f866105123f0a0b4d6fb02d23f1c01a84b9092615742b4849502423eec080857f1faa07e40b7920d2e1e5bf431f81211f7659bc7e186670cda048c7eb8fbd0a02562a0b4c49b1fa600d425c8493004e00b40d1816901fa1f34b6e449b806a12e424996db2e0e00d425c84950c7e124c2ae856902423eec08081f909e64b3404795671f7a3f0c0918666836b0204003828482d304847dd8069020200d40b4830706120c147e18fcb1f8a07dc04881b525665c1c7e984b5092612542b4863f2a4a0ace3d6879e82d304847dd8101006a009c01681a301b65b4406e8ef11f7e06340f58169252e483404780030efe3ef403f8123024a127446242a185423f0a0dac7ab0faa05bc9c7879e82e70e341424121824205cc7eb83151f8606d41888fc506163f1c18b8fcb24de3f241c4811d1f7a0f64b7e82b51f820be416a96490fbd06d609081731fae0c547e1811d1f7a0c5c7e583111f8a0f64119859082e704840b98fc7060a0c1c7e28fc305661f4c0da863f257506d615987d3024205cc7e383071f860c147e282332d3a04840b98fc7060e3f0c03581b5023a3ef404782b3265e1e4cb838fd301b200d425b8494856704747de812102e63f1c1848fcb060a3f141ec83071f8608cc2c7417382e63f0c08e8fbd02420c4c7e5830d1f8a0f6415984191f7d0aceb7e87df053905ceb7e81b50242036408e8fbd011e00d424d8fd50a0205cc77885331f9e0acc31f84bd09290aceb7e82b28a675bf432382b39e920aca0b9c1b500d604747de808f25664ac43cc9275034605cc7e7864700f2232400b80070712122c9338569030e060a0b9c1b500d604747de808f25661df409080d9034605cc299849d0a77161c9e045338f2225e431f804327c23f320b9c035030e05cc041849d0925126e01a849b09ea13fc7e98fcf0b1a502224dd6fd2df606d408e8fbd011e048406c80350346126c7e7864711920e249cb449b8b1a126c249863f093a1e420dac11d035b5c247de41219f7e179c7e781211fae00b401381a30a66036c06e8035035a06d428084f511323f547e98fc70b1a4ea442d853b1e1906d608e8fbd03d206b40908fd7005a009c0d1853301b603743378fc300d6023c3cc886f036a1afa0d6c5e71f9e06b47e8863f0b0e2a0a0dac11d1f7a07a4047802d004e068c29980db01ba19bc7e1806b0f3621742f38fcf035a3f440908fd7023e00d40da863f0d662a0c24a858b093a12dc7ea88ad1fa506d63378fc3023a3ef4047802d004e068c29980db01ba06d44278fca8bcf04847eb802d004e068c29980db01ba06d47e5866f1f8604747de808f0c8e13fc7df81e9109d06b60d181b51f9606b40bc8414835b06b47e781211fae13ec0168027034614cc06d80dd036a3f2c3378fc3023a3ef401a849b0c7e21b42fb8fd4835b04847eb866f1f86191c44b4121805a009c0d1853301b603740da8fcb0cde3f0c035811d1f7a023c090811f006a1a547e886630bd2179c3808697082a3f141c48179046649bc3e987d5257a213495982cb035a) (q (ReplayFast.packedGroup 6 0x247e996e52d4a3f0cb4d8ef12dfa23a40da41ad80123f4c0d681b5801a3f5a0d6d6e52d4a3f0c7dd80091fa65bf40d184ff0b2215a42b7934b1fa9002623a96e52d4a3f0cb4d8ef12dfa068cb5781b5094613c47eb80091f8a026418880db00e23eec2f3830900ce21f49598979269a1de43ea80070106058c1424009ad4a3f0cb4d8ef12dca5abc7eb8475036a00247e583170736179c7dd93db012e06b21cdd6a51f8608cc04884f12d363bc425196e52dfa019c09081a310fa4acc9a687790faa15a40418285030e058c1cd4009ad4a3f0c119809109e25a6c77884a32dca5bf403381210346002443e92b3269a1de43ea856901060a140c3838d073705fc7dd400989e25a6c77884a32dca5a947e196fd0242068c0fb8fbb09660a143ed928b0ef20e6c0418009030e05fc2b493f8896707dc7dd83892d55010602080810ef2126e3ee947488ab128cb5f43978a2e129483f843f2d7e1de441484d6861f4e047df430d830e05f20dacfcf1f8606d47e0830d1fae5abcb7d41b580da5c1c276812103465acc7eb850f0a2a3f447ea8093088619ac185879910fa4acc93a87792562120cb608389036a5ab2186c50f1fa214547ea866b01265c1c276949b1de201044bc830b83de3efa183c4b928e10c167918fd4849f03740404223adfa019c31f927d10fa13d432c8fd6833b185431e400d891a3f1c7e4830505523f0c15a80fb1de23f040208fbf2dfa1b6428481210346132c39c8223049e3f3c183800d0c7e020434787790c2a1f740ce94751f763f1445a83098d32024c7e8424f8cb24f842b8868f08aa1a9c31e400d8e725bf409081a3060e18fc23f868f0c2a06747dd818d116a4c8c006824e833b06740bf817d0afa16241cb430784565bf409081a3050e4a2c3bc9323030e06349c08fbb073205fc7e5856903da10da111c22302df05bc7ea43058db21424265854285671124b4b42a783de52e2111c4fd1f9e12dc9bc421381fa1f320b7c60509da068c2f94169862a0c5c7e190611f95048601a81691f9e048427684f7054d04861098fbd02423eec0808027005a068c1598fd5060e05bc1118fd70b1e145406d83051fa64dcc07d8fbf1f8e3bc40c68ef4860b05bc1598fd504463f5c2c7849b060e05a47e781211f7604047df81eb282220dcb808ef0854f13747e8422382d23f3c1538fc30c8e0acc7ea816f09360c1c0908fbb0bce10da0b7c307054e3f0c0b48fcf02423eec0b7830d1fae191cb5e8fcb06120c3c7e38fc524264aec7e987db107a52f4b4c84b282df036418382a71f860acc7ea81691f9e04847dd8101016a5c1cb7e8fd31f8e12f4185830502de3f5c7e287af0c8e088a186c307054e3f0c0908fbb02020c5c1888fcb1f8a07dc1c6935e860f0acc7ea81a30ad20c1cb83849b1fa603647a1430782423eec2f382a71f8605a47e786651f960c1c18783171f8a3f5c048823329750c1e2b4830d02423eec1838163071219947e581691f9e01a4959877d0a660a9c7e182131f7a04847dd8069006641dc4668fc50456489ca348fc105c60b4c20b926d1f8d14ce23f80832df50c1e3328fcb02423eec2b482b31faa0404013802d03460c1c2998fd70b1e1454b6293cb252e17a47df96d317ba0afc07f466582d23f3c0908fbb0ad20a9c7e18069071a14cc7eb858f25661df43ea85e908fe556c0da96ad1f8117a615388c91f8514ce18382a71f8605a47e7864711920c361598fd5004e00b40d180931fa214342f4430785663f540d180d90bed0a9e1598fd50a660c347e28091060e3f1cb7e81211f7601a41898fcb03ee4acc3d580d90202068c7df9357106e224c5ee82a71de114ce1598fd504263ef4092812302423eec0808033093619bc2998fd70cca163c14c83890bce4b32299c53305563bc40b496a71f9d19be29981691f9e19bcb738fd68cdf04847dd866f02c2058c1598fd5093601a4080858f0f2e4834b7b466fadea05a47e781211f7614cc1598fd50936040401987910bce19ba3c8c2b31faa00d40498fd10d2b143426e466f80d24a5c3cd931f071220f400482990c7e223a299c2b31faa126c0908fbb004e00b40d18fd30a0e3efc06d81eb01f63bc40c685330ad23d0a299c1691f9e04847dd8101106e1e5404984a109673f448fd8fcc8937009c01681a301ba5c1c06d85071fa50ace15982b9ad4a3f0a159c5331f8e05a47e782b91fae191c15981211f76068c259849b071219ba159c1691f9e04847dd8101060a0c247e28fcb071a0acc47544b382d23f3c15c8fd70c8e04847dd81f90ade10da15cc58f1f7e14cc7e3830b096604847dd81f902d23f3c2b78101106e06345ee82b91de114ce29996fa8b23191c21b4533adfa04847dd81f902d23f3c2b784370c8e3f5c299858f8122024c7e286991fa114ce0908fbb03f205a47e7856f02025c3c41b4437a85229d42454213842614cc7eb96a51f8604847dd81f1011e05a47e78101004e00b40d1830b096610dc06d96d101fa3bc47df8fd3031a13c47e4929707120e3497b44378a663f5c0908fbb03e2023c0b48fcf00d213b428785150a121e6c7e88fd51fa620f4221856f0cd6120a109c1211f765a947e18213071a3f2c1c48fc7086e1642109cfc7086e5a947e181691f9e04847dd82131f96163c4bb86639de222447df458f9f8e084c7e596fd0a66) (ReplayFast.packedGroup 6 0x2ee02993e6802f07fc0ee400f81de4f72006c3e51365002602e9636800f1b2428786a0800b001cb4d848d001203fc00b8fd11f7e003c7e7800d1f763bc40908fc3000a1de43d3928b096a481c53785690c7e5b54449401789f205ba002cfbf02423f0c0068fbb2d363bc40c6848d001203fc05d8007001e3f3c06e807d002e12d40028fcd0be2176431f85692cde48344494121853a00347dd969b1de206342468fc70176002406e80c503464c8c3c087f502423f143d8909f1f95048605d8007001e3f3c33091da8177001c1c480bb1f8600347dd969b0cc502ee1c4800f1f9e02ec0068fbb00120374b4d8ef12d523f040908fd31f7e063499187790f4e05b42b4933e8243003c7e784f309ea3f547eb866d060d003e27884fd02de3f4a003c00d1f765a6c778970f001a3eec2f3800f000e3f0c090800901ba5a6cb798ef0824300240908091011e3f147de8241295a5a549134007ad363bc40068fbb2e1e00347dd800901ba5a6c77881ad082e001c3bf87c51f7e07ac7f085c90449001e00480dd2d363bc403e81690006001a0d6c00f001203140d1841082d30034ad6400782d23f1c0068fbb00120374063969b1de2019c43e92b324ce473c3bc87d5000e15a40418287093a11fc31f84991f9d05a6007800d1f76002406e969b1de23efc0f592811f920e2421281690122023cb5b4169801a3eec0048fbf03d603f47e980dd018e5a6c778806710fa499c3bc80050086020c41b8fcd0946520200bd69b1de2010c00480dd2d363bc409081a3061e01f2007c2b9001a3eec7e581f700120374b4d88db1de1003600480dd2d363bc40338121034600342b4800f01fa3f4c7df8017106606b40b493811f920e642c38fcb1f9e07b425188dc835b002400780fd1fa6003427884f32db23f3a0b4c1ad1f86005c9458169071249bc7e2800f05c613020d6c39d02d300341118009001e3efc07e8fd3001a15a406e969b1de2048425184f10f2a07bc1824017801e0a843bc8009001e3efc07e8fd3001a15a42c385831f9e3f5427881ef02d1003e0068223035a3f0c006856906161de4419928b001e0c340da8287002e121a186d69b01fe0022007c30b0ef206b47e1800d0ad25a6c77884a31fa606d42c1800f1fa90c2e0d68fc3001a15a418585831fa90c2e27e830b02d3002406e969b1de2019c21b81b51fa6128c0b441ad8242068cb50839d02f905a69a6800308a9003e27e883300120374b4d8ef100ce122c008830b10f9003609081a3096500260048fcf001e0034288839a801b003cad6830d001a3f4c0b480091f9e5a947e1969b1de204840d1818502fe0e240c381ad0ef24a2c1428289000e18fc54193951fa20e5c7e641ad861a00347e980091f9e5a6c77896e52dfa06b40418fcd093a1124249430d801e00247e7830d1f7607e4b6d430d8012088e2c38fce801f00347e9816900123f3c03a96e52d4a3f0cb4d8ef12dfa04840d1830d1f8a088c7e68043094a06b44bc927d0ef2024c007863f25163f445378a83050a142c1c494851f960e347dd85a302f9088e1868fc5013200347e9816900123f3c03a96e52d4a3f0cb4d8ef12dfa019c0d1844904464acc0498fd10a16521406d8fcb06220c9c31f83b524fa1274903432780123f3c0498fd10a164f82111c30d1f8a02640068fd300123f3c03a96e50346088c1938495290a036c2498fcb06220ed2193d69b1de2019cb7296fd00123f3c2858fd10a223f54a5c87ed001a3f4c2898fd70d9a0c9c20b830d1f8a068c25b94411f9512deb7296fd2d363bc403380091f9e142c7e885111faa52e43f6800d1fa6144c7eb86cd26363efa186c00d1fa605a40048fcf2dca5a947e1969b1de25bf403381a3012208cc83b94c5256618fc3f2886f0efa06b47e68449044654bc24a8fd701b21b3405e82cb0d76105c1fc93931f95088eb4d8ef1001a3f4c3be81ad1f9a00242588fce835b010c25296be801b003411180091f9e0c3431f91d1035a0e6c2c695ac861b3f5c0048fcf0a0a068c03a8223035a12dca428fc52d4a3f0c0b492bb0fb621d494d86b8835b06b47e8809300123f3c282816900ea5b94b528fc32dfa068c25e9077061a157225ed6e52dfa06b47e880932d363bc4033816900123f3c111863f0be247447e680430b0e5c14933430d82d25b94b528fc32d363bc4b7e80670242068c46688c9000e0e241c69267061a3eea25bcfcb03da3efa111c009096a3f3a0d6c0091f9e5bfc31f84cb2d4a00247e796e5035a3f2c0b48fc32dfa481c2b496bd0b0e3eea0d6c0091f9e1144282816900ea5b94b528fc32dfa068ca428fc5096e5024537863f20ee161ca018fbb03f23f520b4c1ad1f7600247e780752d363bc40d196f91fae088c7ea84f309f23f4c7e8929f02d23efa111d6f91fae00247e788e30afe3f341118fd3096a0c2632c94a884475a6c7788043017600247e796e52d4a3f0c27784a52d7e3f443bc8223150506b60048fcf0242068cb50858702fd002609081a3001202ec0d683090ad212ceb50817e87370c2c7ea400980123f4c1cd96b51f7d0e6eb528fc300123f4c0da96e52d363bc4b7e8121034606b41848569030a05fc1c481871f4d06d632381b486130e6c27e83091fa90e6e0048fd32dca5a947e196fd0b2206d2184c0091fa6141cb4d8ef106121274b6785408613)))) (q (q (ReplayFast.packedGroup 6 0x50528b5d2ff26c90c8e130826f00710896076832322d6089297fd2ff17320ffc5ad532f841e50ca992c7072c014c8e2cc83ef23292f6e2e385cb17b54c061fa9036a5ff0fe41fa8b6ea34b0854b164667a342460c36691a4876f199c1db52fba5c24c0492052f7a0ca44740c490c2a5db599c5c4417384563efc0b952dda3b60a6418a8732a5b7070cb1652d987f2232a6b7cd6f2d194b561fc8a2ca59b047cb774123824606f22b9c54d0bbe15ca961c5b911954aee1ff92ec9a7f1c2c3828d3ea553170c713529b8b3616b4249920701b24df494d52a58e121c1474f529b8dfa1be437f869b0d5242d435152899d4e3b32299c5250a65052e75a84611cd904ee09d814b00714a0610d90b6a4fb081cb6250a38e0e428a7f0c1eb1fc149b604892fe92fb13d44be4f0f83ea3c3a3c5c1f30f15499e26f96eaa4b313c4b414883874a220a05dc19f017541e606f907894bf0cdc52f51f1807a47c248fc1c3123d1aae39386aa8cdf1334337524586be5892914c6a52c3d484e27a9352a20b1c2488251cf89da4f8a8c6c70f24511b0e35286c28d571c14355517f9c6639242eb8e40a1c7017c92244d583e2438a1d5c4f909be17fc26a95cf11650e8e01a8037074605f40c080d509220a621d1c3a307564fea883c05d089611ca214c42308521d023f8c6f70fe11af60fd87430d7943feac491b2a1bf1bd437e87aea16f58b4850d2fb248d221e44391d8a13f1ab48fb507f87ea408a838c3e91189418679183da8fb3058c1ff834d0fb140c61f79604a0470d34a704fdf8e1e0fe4981954d0e913f6ea4c872a9faf04a4ad04fd5841e58b2269c4d309d53f4e14b902a82c31acc3868f4282bb05840ae92869fa3183ca884fcfacfa3f3695691dc9f97083c8f392fb2c593f2638380af08ba495c45c8577116d3f1e12b8a1e9f8b45fc81182d723193d8e7b18f8e9f8744a4867818d1f353f06046806701be567a7dfc7d30f0e4b0c97c4fbd89fe191c9524fbb83de07b44654fb78d421a6c18886c89f4f1d5ca244f43a9ea1b3a1cdc6b307353c8e04892d4813b02747ed8fde9e3f58849fd4f0d8b4e0ed277bd0df28c53bc688490ab031a3dc2684c2c106270c4c14c4bdda5522cca53ac5a7188129c69b781a494d30d5cab6419d8d4e0672331c3f30cc527861a688ae9367183c46788d11102222cad145fd919617f4a9048318092119441880a2935b095c44087f92aa618aa4c5c60d0dd253c434e497987f2491c46588c30bfa209cb16497787f24bb2475c54903b90cbe1978755024123762c18b3a918b0ce421c4899862e081c44c88c507d24b640f248db899614fa466c1510aca4f5a462c3172c1d22d6014900d081e283a456c4f12821229e0f5821e9133534c2084897868e41c2449c0752c4d027604e8fdb21420b6c85b4891a7f6124a441c2030626102a43ad0ff1ff20b64883486d87ea0ffc6ee485b8a061372427c4f92919115622a84f12aed212e0f0805903bd20f6147925882ef0f14149840702ed1fce35490248fbf0d5cab492888f9b50e413c830c8f630fac13c960c8f5f4fec24b47ad8ea650b23cfccf51a111e6e350850f2a591e5635286a906811e467538edc8d771484425466f833e58fa336c3f50cd7083ca4a466587ca514a1dec3e5135e017c4d9414986ae0ef40a483828cc70b0c1ed45f1841e54822f4c3ef03bd176638285d88bcf1cbc0c887731181176675e85a38e0a1c242ca8e9e8b230faca2a458fab1a1b422aec3eb04da490a299c5211cd9144e5e585cb1cd9130601a802302ad12f62e88eb0896f3a642eb8eb689673ae4ac98eca891b2c5c2e38afe89170804a5b44878402202a227c75707d210ca21bc61b0c2a1a3a212c2a508610ed662085c1187d0e7635685428737183c44143978d4a261c227869a861b1abc31e41b78d621cca0b2c1b724e21c7c38c87030df205946ce830d072e04a40a9925319910e5e37b893a861b0ffc186924711721fe440792eb19920fb40a983810b6e262c992430d838209340b38cc907fe0d342db88cb29b6494c0c381f90096040c9cf416787da50c20b2d653036e49c40e0871f069a0ffc1838397248e536c46588b902ce05942ef87f9101e0c346698219145a4bac0d8804b13c10e5e1ff8b0311950c9e076926a861f48bc97082c90f7606c2186c6f91ded0c1e1ff834d060b058ca6a41b7a4e21c8492388b9110219dc6a581b718123e1463e82a187da1be437b82a0836f1c8438f8d3b0dee06dc22e8306836f1c8438f8d3b0dee0c1433b8d4b24e2491c45f87711172203c44081b7060f159c094815318fa086467c41b78d5247dc2d683ef0e3e1c8423784690c521bbc317824d060e1d546a7830b036e33e2185c6a929ae0bec3589506836f0fbc4d6822f05860b3401c8565036e543c0c18c7d1f6e5972183c7210e3234343ac90e7058633e4b2883da860b1c84938871f1a761aa48fb83050eaa3434b2888cb0bbe3502182c7210d5247dc38c8d4f0eb21c8468f9271248e22fc3b888b9101e0c1435886cf0a4234ba182c3ef0e3e1c8438c86f929ae33e416185b7028e557463e8fb703bd0ae6af381a48543054c1c2824d053b159c22e862e844756f411741b58dfa1bd41d741ad89e607ec43e41a387d250f20b7c0ed256505b6b0a960707f60ffc55f4169839a4bba090c3e90869) (q (ReplayFast.packedGroup 6 0x2794117429d80c254fa015c3d307ca285c332893724961bfc1ad824d0b5216bc2cd802b2b7e16d4117822312821ca414e83ca92831c2438589a6853b22e4440829c879717244a0402b87a61e741e585af0b5246541e9879d0796166c1f2924b00561c243858b608057199413983d30f3a0f2c01585a9049a24dc80991530e523cac40a43118d361a8418890b4a113172c5be50858b8e35e21e5c3e5029a0f2c925859b14e3077c0f2947314e1404e1ac8a1697bf2f2c5df85df17bd334e2f4936e835f520c0d78cd2817b13d405e4eff9dfe407c07890129dff038c07291889dfb066c56b4d3f970e06ac6e8475dacfe00443ae4cc98a7229aa5edc7091a7d20568f18566880b3ab499a41f383e610141ec88150f6e06ca22bc4572ad12ab677f8834927313d436685309257185499f8fb6924f18549b949238b8e172c49c48839f962ab23f7c47f1df50b2611982c88f73247cb25807c8f6b1ed40f881eb03ee43a23dac7b503d207cc84a47b5a11242123d1cefd1f1d1e761f594fe8f174ce40f2463597b62edc2e48e7c8b1b4964a0e9404888b023c9a042ef81be23a20f3c0c301ae151a0e4d16b25fe2e120d7cce30bbe33220acc5d50ba238fa09bc06f00a64fa2099d06b06c64e4c0ac940f21f6041417783eb07ca06bc1c48357288e04dc80f804503921114099879d0f461ed4945858d12d6220c0f3917a8b1b0724082808f234207cc9e7917b05c6258ca518311231245941d780d501b246fc071806b0e461e5c2fb850123791116892818f056e3e5a0f3d26f22c906be17783e507d64e4c0ac836320d6079c08f8383026e407c206940f21f607240228105035e1ee43d08138835f503c87d91a103e64bfc0d741e7a7260564a0790fb20d6079c0e1912483cf0bbc1f2873d02b24e4c222818703ce01ac4958927124645941fa8883234111160be93d50406182c8d0912522d629b20f3c2ef07ca0fac835939302b2503c87d810506c611141c18137203e01143f781330f161e743d087b50b1a03540f38203294606bc8d083d922f516360c2863523120b5c8bd823b2946489c18891a1237e07cc78c850109fe46f42c691b28c6b0b8c8bd93cf29164682222c2ef07ca0fac835939302b2503c87d810506c60dcc1ac9149009604cc3ce87a30f6a1dfc222901f252a3e5c99d91892c8245ec9e791a10406522a222d06b06c64e4c0ac940f21f604148a4804b02661e843c482ef07d61fbc222878a85df41ac9c98159281e43ec038836324960e1c1c094dd06b618d48c482ef05c60a6c80f917b22ca01140e4823300d649ec21d95bea4f7041404787630ece1ee43d193cf026646840c3889d840605f23f7c0e1224918d61c3826d0c691e2e08281c9276d18d6925838106b6056431a91a1040605f40c386f90dfe0e1c8359393281e43ec0828363026e42bc80f917b008a072407182d7276d18d61c0835b070e492c835939302b2503c87d8105011e0d8c0f994ff026e407c02281c901c61e2c8bd89632946459406a831100d605f48df818702661e7443e942509fe46e48fe91b2881718d42394159a0d6432c0818363224a06240f5840b02b2407a222d14907064be416c8359231259048bd440b888a0f941f5912527260d8c94a8f97026e45241c1944706b2227406280c301ea0b44205918922f6468420c87ee913b11141f59393016104de9c9805b026e02aa222d06b219644949c98363070e111480f805b026e09b4055444583d606240818159808a073407081330f421e243e193b0826f4e4c892906b01e63e5c0c7803f01ea462406e8363026e432ca0790fb020a070c0f4813324f61e8c20b84190efe4684962888322c904de892906b01e63e5c0c7803f01ba0d8c0818159093a01fc09b877a82b3031406180dd01ea4624892906b01e63e5c01f818f272e0f940ac81a506c61114569889d083243ec7f391a0a72f07ac835810306c6492c1c0940b21f6070c93d84170832102c8d0444581e6449483581031f2e063c01f80f52312037406380c3018a0d8c90e917b01224e5c87d81c302661e8c3bf8444a72f019c0dc8035272e1de403e539783d61e9c43e96730ad211ec24991b280fb00fc073818f00f94e4e0e0906b06c644949c98f97007e039c0c7807d0ef649dc0998103020a432c0df90faa7270fb49c7c2b7070d4e0607e8546a6fb0eeca3553798dfe155c2ac95bf02cd41ce8398f3ea6e709c4186536b87de2ee42e183ef17a54d7e5dc93238b862f4a98ac2cd049520364488670824f188c12541238246049a092c1250b2a4c8a1dbc3f5101a4c02092c125076e53bc98a53538b924daa95ac5c526a54a8e05292a325694d5eb158d88824b16541f783eb229d048e0de8125006a048a1dbc59507d60fbc9ab914e82471c8c09181bb281e035c100945103fe0edc24a53578b364d5c9af83ef26d717042e38baea6cb171c5da535f8b924d5e2ca83ef26ae2c2c2e28a86a6af0fbc2ca812f17964d4e2e18bb0a6a32dcc0978ac0a62b0fbc2ca8da68ba70fd41a691e5292a536c45c88c3031207bc0819673101e209c3d591dd206e106c3e1809103864c540768ef50ba6087a9a6d3b90e66143e28784dc85f3025417c50a1a14210729a3c2c329ad049e37e86fb02f2049a6f0cde1171a170c5c44de18b8a172c6f0534596e217146b5533f8d8e) (ReplayFast.packedGroup 6 0x9c1e486f0804f006c37880cf00ea009c1f4815300e1006e03a802707d2030403287570e82006c01481530f160e1a014c01b00ca403401482191305006e03a83c91e7a00a41df89a3068a403438580cf004e0fa403287570e82006c0394065804e403403a83e9019e006c03283c9077e10ac0148f3d13461c2c1a28073a4a204a417981e480cb40340678075067616c418c8065122e23fcab886d5114622ec923891a80cb00a406780d300ea0cec9c0822f1416550429189fa804f009c2ca822f0b2e403a013c5b100ca01cc00d802702ae55542d88065013e0682039c5b100e6242204fc5a5296901ce04f8075077e25040148065034201cc2d289a280e700a403994bf0de23cf204fc01b004e16c403281570182033c03a8331015624644b8894f133604bc04f800480cb033c03a83e507920194038c2b1070d019603a80cf00ca0ac44d740658b62006c03a83c90182033c19880ab00e2019448c8971129e28dc4da81631fc6027e04f8a26832310f4232406592821cb445f88b711821dc44008773124a16c4032890880df10f44ec4065805201d41e483e500de0194039c5a51259019603a8757005204a40329547086616942b283f311c227fc5b094e102c610f41a8834f0322064c10686d280df01d41e4807300e201bc11782231de2551c2e480cf00ea0cec18c894b0da2191c33f894481a31d5c21c40cf81a2169406740d1819e1314117807501a20f247d8892e81a31bc4067d487044e40342ca85a9019e01d4039806f005252d479e89ff01a2268c1df82c1141e26f412694e281a3479c45b88010e1200a403a8757068a52fca70892d07e60482067c0750eae034406783e5001a0f24a7c4227a01a521c113824d00ea1d5c013801b055a16a41bd8156855b00a4094807502a6088479e83bf06d6268a113c12900ea01cc03782c1077e0f2401489a31e7a1c2c92989bc844705342db42218eae08561f48438832b280c1c2413982a6281a05bc15f03f6536a05ac227016a088203ac21509020f2c45a85b100ea2454383872d1172203c11180b707da0eec47b815311f102de37889dc80eb27742d283cb045e086c05b8223055a065409c807500de569c7ac4139845e0f2c10d82ad0342088c0ca8139016e033c069856f0bde23ea09cc139016e120410a83cb0776404c4d3454b89e2120a156c59713b904e605b822300520f2c03a807300de1914117821b221e3d340c59041027244442b2910d008610f422a8569032b054c0d041398996277205bc07300e202dc84783cb0a96277205bc3cb13ba152c15680b70b42065411181c10052162c45c88c10ff21dcc0c8803f01021de43bd928b24ee0a241438013045642ec09c458b916a12044ee91e70b2e28ca156c5a1032a120410a802900ea01c42c5909910324244156908d045621a48f391e5255d21a698683ca8c8b16944ee458b879600a410b820b0b1516861e589dd0a9601c40378f26832b27741e581950a97086c4d9419580ea01c484c84810e0e1cb4460877303220654322803f0252120439688b7044607044ee802900e21bc41b184cb098a42742b396bf0a961dec4349277020e04e2240c9dd0902169411785c1149112064ee85a10429088e4ee859713ba16942d5822313ba1bc410a83bb0b4a08bca3d8481079627742d2822f0b6224cc477816304365344494448193ba16942404a0782ce280e37f856693bb00a44fd85c31405269635791f6916b085445a89a5201a0f444ee45a187a216824d2c9b30b2e22d410a85f90342171c1e88a26920f09b40b348b58052241c4d2807500e622d4358861b20b122d633f88b49367169411749078cfe241c45ac72700520f2c4d988b507f226f2483c215005218fc4838a070e4e16c48f388b9110201d403989b314121d0c30d91ed0e4227ec1eb85cb054224b2504c02907964b644de49b38cfe283a4d2c67f13fd241e33b8687141123d61fa965723b923961f782fa8b6300a42d68a16842b08542d282150b2e23d411785b1136624641e589070342479c1b188b911ca203c47b89a502a60fb447cc1df034e4c0447c49a58b6223d411785c911dd249649285cb134923d62d6821491cb01c403983ad07e623943f888f52a2a241c7c5891a971707bc10f45b18b620854378c5970b4a06822d8c21513660f2c06980cf00e201bcaaa95470b2e16940a9822f0436424c2d88a370ade17d452245b180e208bc10d909300de01cc778901328f60eb4aa183f30e0650d210ac9b3079601cc038806f0052403410a845d0de216c47d8814d1e5e52d41078ef121262e2c4d19013871a52522d8c3cb1e7a26cc8068029043208bc809954b171616c44d150138de2051c807c5c91e5d08663788129005216544ff821913793ec60a983ed1e57159c37f8380971701cc03883ad07e6548210ac3cb0de22e2c2d48565028e08bc88f82151e5d2e2e37894b50aca2d86038806f2d09285e2d495808de301c403781a51e2a52d22d8c70b0e5a22e43fc807300de0d141b386f11f6116862d085b1034126ceaf986890d0a285c34683cb00de2d8438880291416281c5c58fad11a61dc436883190cfa26cc5044b8b80ea01cc35886b320c628225b0c68d201d285e34690a893cb183c23f862928be3c724eec5a70b320682332cb8b21a516d6356966887970f2c2d289dc8797))) (q (ReplayFast.packedGroup 6 0x27fe8bf85d50bbe38d247dd63d11f51d861a681c123ca42dc3b094db1172062494087f9101e5334b2383ed02a656824fdc351129621b440485a913f62b4c18385951b9d27ee0e0815b8bf20d348f28f252bda1d84a6d88b9016e1404183815b101e591c2ca8e230b8621c24a5cd790b8635f2404cd891caa37744048e4f23ca405445c821b101e2bc481b8147034e077c2f483ed188e436c65a48099b1216a4578834d29b6058c7224761869a479479295ed216e536c45c88c30a02203c41396470ec24c0a1a8c86d1a5233c468283511a3e4a047c58ab30b36346a1a8c595175108361068d271cba391c6c3834d07fe170472685950b5238f4577823382c6177c4ca422d9b0e3974723822d0b8216a4726422d9bb6349c577822d1c7a1654726821b0baa3ffa116c3ff231a2024811420d845a08341a8894b13f60d344ff83ff188622e440790370ff20d3411985c503960da465549ff8e162eac65a92510b9204bc72785a915e127ee1a88d2918ee2d747d289ff025e16a4559494b9caa348465783ff17461dda1a8ccf1190a1c2c1a2925113f616a49a8422d8382083411683511736252c691823387fe0d343858c43119622e445b880f100248bc9708393072207d408582331c51348e4a58cb518863e1445b8c4710020cc471885c71c9e16a4729859515e20fcc8118e3e929734a469183f318ee4d0c60283311ca6252a691cc771a52310c9a18a33081e22e46028d230d62203c9a393ac97370fa472a8d21195e0ffc3bb8fd71f490d466c08cf1190a36249a18c171ca20cc41f98e53128908b60e0820d10da0d4462188b9116e203c400822d17361c2c1a6903707b60e4c1c881a703e2042c1198e291a491d8607687609c53232c81b85b919564d0c1874d258e1632d49288f85025217a46234b9b988622e44078d2918ee4d0c7d28a2d180a04a44dfc1a70bd108b662188b7100247a44368d85137e33c46428d891aca103c38586dd2982232c79f94950ede1ad4a89420d973608b47148d25041a0ffc5cfcbab0b9638c2106c02b1e5e1c2c39488cb1172203c81b85b9041a2e7a797cbab15e2310c2e488b71c9e20048118e458b2a38fa692c86d17361c2c1168e290e5222e440790371a4a3cbc5d381ab1c893cbe7c38d1d136534964079037175637740e39494973728fc116cb9b1c523494385815307da1ca445c88b7101e200411695a125c108b60158af11e5e0fcc11694ec9e5f408c71f859529d934965cd8e2902a60fb4436870b0e5222e440795a1206d2e6e7148d251e5e2e6c1f9822d12952e6e4a5859517353cbe4368d29248e230c41388b9101e34140a983ed26060c740ef8c05034e40b44834e2993ba33c46c48f2f1c520fcc11689449e5f3624678886d1c5338a46be4f278662298c7a34e538eae0482728d247116e47a435492111afe598c6be4e4387921e72714d247116e47a446596630bbe35fc2ca8d7a9c4b0b0c4c54dd5a55a530268ec3ff069a1c14af691e5202a22e445b88c31e4a07bc4078801104e14049178391260603b483b4cad863a28525d1cba31c85310e39592470e1634a25cdcd291a4e34747ad8d1a8d8b1b1436380da90db2e6c6828b9b10da35925d4cd291a4e34146788d1d1a36177c96c4b9ba6ae0fd4b158d2887970f2ca0a4b619ef2006a534c80120fd29262e58e22946f17246564a07841a281a519c60f1f91289e53f85cb15c9285e2e48ae8941f061c2db49b5936a2e9a015c14d0055282e2aa88f89413083c2cf4a07973e170c5cd49ff96ba172468f49fb96e617246bf49f993f2172c2e48e2693f32e842e38b9a93bb2dcc4ecc5cb1af10cce19980da937b2ea42e28e46936b172c71649b3970e172c6e649a783ca017417949a3819e1a8a4cec99d09c2137c80c499da352139c80e499ba50604824c1c80b29a525c671785c31c8d253e72285c31c59086610c8e289297347c2e38d18928b42146bf49419b9a171c6e9493387ea086c91d902281a7034c725492f995a171c65343519b02394c7288dd51a420d44657492d8aaa16da494c10d0581249607c808892372cec0ef4919ac72077a48bc15326f924568768cb0901b1bec37f880c921354cc0f2486983fe077a40ac33910d1006e00d8814880b006c20248ff8036438a47dc01b26f10c8e00d83228277006c09d48cd803623323d8c01b0f611f3600d87cc8c63006c31848f98036570a3efc01b0fbd0cbe00d832e91ef006c94f400980360022477c01b28f1238600d899c8427006c10948bb8036584245ac01b287121a600d93629033006cb1b4239803608e23f5c01b14d11e2e00d961a8de3006cab746d380365862334c01b2b7d191600d93ca8b63006c9e645a1803647e206dc01b01b500e600d80388b17006c8f144818cfa2baa1e5d2070ce10dee1f6942c86d7416c305435187ea1c2c1a392510eee1dbc09481a7063a17a462142ad8c365982117c2c30d3908b61e4844e844f1fac43b91d70c560b0c306869c8433170c721420d8b96171471241b78e3e16da0d0c8a12a71064e067870081a7171c71540cf803619a2060c59f2b0a54e2055c2c3036d02863548740813f0fbc60b4047808e0b6411680a125820b1a03ac56f0b1901ce00d814f2c3901c64fc872880cb04540bf4029ac4605fa00dc64500361a34a434027894245ba00dc01b00ea) (q (ReplayFast.packedGroup 6 0x77a88ad1150e552eb672f85c5175939c69578e710b8239ea831d0631769444e4b28baf975e17242e28e6c9897312c2e5911298972cd42e28c4a946f4d5c2e58a36a6af36342e28b74a11342246c852dba5aa4b6c97952fd849a0b828fcc1ed273536769758cf69797093436e4b7987fe3cfa180c099012a0c0217fc6ad0132025497e82fe946f170c5bc49658b96170c2e38bca8de31bc48fc47cd9b16171c6ce46f18b961bc22c8ca37169109e64b282790f9a1644b2a84710f1529265248b9ca0bb170c5544b5ba0ba2d6a9aad42726a9115621e8454a65b149462653058b2a454a966c3350d5a298a81cc18328e6295c0619038a3c7574c5a74f29a3c63ca25a7c8fb26592a1e54385c71501185e54285c315010c363578271061a59dca50861702a22d3a135c27504d545eea2685b694c70bec18191db14c541762e58d06975f45ec5d74adb8d5a0faca2647b188d611c42b287b08f9b0faca8787cd02aa0652544ca8920ba2b6c70451a9ac7a46a249cc0f1127115ce3878572915b03bc982432981ce22b2015c3e5005509ae194963d04d53ec6b1e8fb094b70e84966415d80d20572466c5611199043e0878a5a8f371e6c34e487183ea21c222ac4a308a91ec64b287b0a6a31c2ca5f534781da5b2a007c1ef001d4c160f79304a6831aa4af847cd92ca1f3299dca5712312f5e82d81829723117c308862895132e44544821b17ad48ee29091de8de3171465c402b879248ec0154329ac7a1bc214ac29506520b0247cc71f0dfa23e43c553398dfe15642ab866907054cd65cc85cb1bd94c361fc85f0a5ff58f47d885b6a58b58f409c846902cd23e624886709127224c47c52c184e601841c352459a0a19a41c34d23ac5e045ca694907828e17a2237c9070272543c1ac846f1a4536ce5888e0920fe36ca91bd2e3246d0ae61f483d30571353e2a788ae84fb49146a7426b82a604e42b3827d04d51f7e3ef85cb2d25486674885cb17d545ee2e08bb0a1eb45ec65e40d187ce0cc40684f678b962e0203ad1a1233a430c8cd901700ea468a3dcd0f5233e3e3c8d1911d20ca16fc3dc45858b0a486225bc4b70baa3d9a8d4c3c91f63054c1f68fb1070211a623784690f15319e62985c718cd37ee6db85c71b31345e5808e6b20fe36620a7cd171bf635dc8118ae280e7053c139826300e5053e1f693f7070e053c3c5407387da01cc3c58380865f031406180c7082a0cba5b2d1a916c91af628086bc96cb2d7c2e38b64a3e7172c8f952af8b86171c75b4a8b95f62a2a94fc80f104e23d2135c26b0b1529c61e98a7082b71c9c0ad4e739ce62edc2e18bd09ce7172c2e28e72a50337a42e58b94a4f757343054d359a6a172c5b552799982172c5aa525388d60d6468252318e5a48c491752458b8e34d291dc275149d29c61f4859b028e29c28fccb4b0b862d328f1c5cb0b8a34b28d4c5c90b9634ba8d2cd390b962dba687cd310b86350a55bcd0f1a96355c55b928119f545ee2e18cd4a05b40b46d94b6796ce172c698516f8e0a1d1a1cec39d0c1545ae8f288c3104e57b42808feb2baa07bc193513183123faa886c1152d852bee2e58afaa1d3172c5d250e38aae42a62ac88d4a13316a494e50958eae47d2848c2752485423e198822091ab09dc132803890cf101c1d6442790ce23543a444218842109a846c3ed2899421628a860aa0ef0fc43d650638b8a172c738500d8b962d22804c61524992ea65d48baa8fd7402480645a18b42185c3f550598ba23b5a820cb530b9632fa81ad2471186209c45c880f07f2538cb279302a05b171c6c8500da01a2f62809d4c705f5403e2e38e64a01b172c73d50098b924d927e4c01f25253d6e1f493aa9e9b16dc7a5c5550b253cf64258f2fa526534a742c4dd006e0b4272ac8ed0d3d0e661cc83b29ca333142e38ce29c8f014c2b34e458b1622ea5efc12f17bd390602c83029c670494180439986ae0e640bf8115070134160aa8d049c53432c0c68f969b03050c0d24d7f8bee182a69fc6b11e9528fe51f8e089a4b14144484d2388d200e2690c5df2b31346e237943a9a0b050401c4c43877e0ce421747df979a170c5d941498e420a5c1e28c4302921f7a657cb910b8a37fa621c35f2cbd30fe975946726052e8e2e18e8896bb171c7424b4f827e00e251fc5c71bc927ee08a83b293b34914b18414984e605224decfad22625752404c55b11f103461e980d08ec32ccc2e58c3a86a3062493c422d82b626f4404820d845a056e106835102b627ec51f92471172203c5a789d907fe40dc0d58ba30ec200ac57383071c6616542e48b5c93b327645a7cb731e4a2d3c2d48a7f060e16545ce4a3f93f608340ad835117562ea461f83f317561c2c2d48af1287e1fe49728a3f196930fe6c48bab069a16a42ca8af11c7e5384401880f206e06ac7244a3f87ca525a4fdc351147d056e1a8886d147e2e7c0ad89fa96bb06ac72049fba48e232c5ae88b91186203c4139037169e06ac6e891a51c81056e51f886d248e22e440789fb206e34fc92388b9101e40dc7f5815b041e06ac2d48ae693f716a44fd4ba98b92393a5cdc80f038e40da5aecd6516e640246bf49fb9aca2dcc81a8ac086a30d44404c60304191d861ff92471172203c65594e321b64eb41268c3f0586297a1a8c86d06a220244a589fb0ec2374c79285d51ba1) (ReplayFast.packedGroup 6 0xac15b803503021ec478a80b310e91ec631083770e021cc42db461d80560464131827304ea1872333c0d501860d0230ecedb006a199c1c080b30f6221d478a8f91018a030c06382d10be6187243ac16d081a06f47f98a868f633b6c059853f006a05f4b1c93d501aa030c1a08f910b0e10342cc820d0e3620643dc81c92086456a38dc40d1c86072421846679db618842c583771d561c0438d868e8a17035406180d705a2439ca498299281a0b0213ec3412a0904661bf83870232494c0ce411986fe0e1c1ac8d050dfa1be437f802b04fa1a9418884db02320b6634485b682330dfc37f86fd0df21a9418891fd070e04642cc820d071a030c16c438d82fa17cc7a542d986fe0d6437f86fd0df21a9418886931f22150425e427d86fe0e1c08c83591a0a0554015840d0a16031406180c705a205f42f980b30c3a09f45818a9d02da409c8c082d9229909f61688155016614fc015840d0be616dc2b2867d05321b2424c87b12da209f43338585187202741c68a6d0d663f121c6c875071a2d9213ec4b313fe09f23d8ca45097a056230ec6fd0df23d2c22884910d921a8a285c02b081a3e44285816d0c3a17b458191a28c3b16641c3802b081a0834347861d0aca14fc218450b870e3e441bf83591a0a142c7c8837f070e0d6437e8a570bda29142db856502b219f429f84bd0f231264b1a8a808a1700ac28584910b321a3a285c3870b32159410684698a7e12f2140ce930b962fb2015c02b05011016168917287cb2ee41e6c5c51ce90f2628586a287332a3c2e58afe85030a042d2805485030f24140805507ca0e0449b86ff08d2159a140c0550d16054c14042e3a856101214dc62113864824364428182820f243c883cd07323e9c13a826d04c60f9414d86f50502101c91382b10f6210e2140c24d05c60eb4140863522a2454c12a8e7085c71bd40bf842f0866035417187b085373e9c1e48791079a0ddc14d840902fe0a7c1d9479180aa1a2c3c88ff500aa16ac4d84791a35201522e8cea70f224a242e88eb29f4f01543458055235201543468fa69feb19fc02a4fa7935e01547d0c67f136318d48ca935522a2369c49f8e708f631cec8b943cd8b2e01561e48054826f1aa418140558f62015415b89ae80ab575c02a87b107ca24dc8f5827513621be437e8359026e067c029808908d60ce4a80863c80ab0f3401587b1055e01540448f9fa4c210ba1e6c3cd0b3224dc90b87b107ca0e1c02983cd05560af434788f9085e0c5c20a80c3033e02226aac4871e951e8e3d190c28f631ec42ca83cc913b4f1c75546618cc20b023d8c3cd0b321ec214dc3af053610ba3d8c7b107ca4244aeb868f06ae38bc1e647b18f6216641e647b1879222746aa95d7126e0f94158868f070e1ec40ce4d55926e0f241e683e51aaa1876248861d14360d6c1ac92449aab227415883e50792575c29f83870aca19dc9bc489dabae0f241e68f9f13621a3c1f2838704e624dc14f83e5070200ac217878b06b622746aa4f9fabae0f247cf835906ee0b047d08313862610ba7d0d5d71f3e0f240aa89370f160f3429f8677092208b42b284bc9f3f05040aa8937079a47ac505868e9f3b12f44fc4ae795ce2bc42ea8ae89ed3146c29f4efb8ca615ea218cefb0862128425291c69df747147ce84a323853aae30d88088b3b19142ce4e439df656542508ff5000a390c0e2903c90133da440480389c9b54b47db4e43a08e12848244e2f8c36286a6aac6f911f212443d28f4a962b396471785231c990f361e483cc95fb058c04e4aed95da2b942918ae895ef36ec7728b1d1aaa0c1c75544319f3e127c7d043cd80560f942188f91067223141e685b688630f94b3584308d274b0404d844b1db510c63498af70861196e32d82c0886310dc01583e50b6e15943ab8fa7070e390c8268263056223849b9843095ef1a4c1f293970aca0e1a546cafd162a148457b4693951a10dc932819d0d1e0f9490b8359070e055449b8edb0df21bfc01585b71f4e1aa49be82c12c82408422d86930ce1499654683e5005649942db4a8d87ca19f49cb89af242e0e1c37e835902aa169c46d93590fe650dc1799641150212f478681590bda2a32540d20715014e5e15883cca727481ca548986a6fb1d5c1528438a2ff45fc7b84399852e0e629bcc4bd045949963ab92649db71e2c76d4afd8a3e149457e4533896614cc29295a8a6e7489ca8086a0a6cb1aa47a3536382b62bba9acc7510cfa4662810d2070cb21a8a546d02122960b648be49a38a86142447b80cd13452a06a5486a28d772a3454786bb150145fe8b084a322c945ce003869ca2db481c32c898693871a7434f809b019d0f361f283cd138527fe8d190cd071a459a013c02713fd22964528542942f285c53f4f778cba22427bac72126b10e661f283570e420ebc20483570e420e627b9c65d27f6482444849ff9ee63dda0acc9ff22fe05647274f739ee6127c7ba4027804e1294251916c804f009c8b951999a1210c287fceaf1d92177c7774f91a93e02240aa8386918b1d5c46244bda1fe3e448cc8f96850f08ac7df8286896712f4259461d8dfa187430f8edb9a0a0e02752c51f1d1d12ce7528edb0bbe12ca25ed593097a12ca7c8d579093e3e42965c0d925954d5eab991bc8f6318ec929921688f31ec423c48b5916a1b4ca8b52af8e7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6a148c67f0267158c13a82910266169c34745638266169c4368291026610dc347942b08e211ac3c583830ac6268638085950e4921b614883cd0d1d1aee93d808886b3280c1c142ada672159a148c67700e61cfc9e383eb05224ce42b382ad04c60d647bc88e0871b03546bf43598c364cfca5186a0855b01cc148873f278e4ce42b381330b2a00ac33e820d0b52186c20683eb07da0e0c37c835906b60c440c0950b1032481c02b82ad0cb60c64333940b1e2a05b47f986ba852301cc39f83eb02660dd41be802b0b520554436840d05220e349b0919a871b04cc03985a9005619f41c683ed0ccb07242e589a0852304cc039873f0b520df40aa83eb06ea21b4148861b049600ac33e838d041a0fb43ef8a5708c226842b082c3081a531c32e89a30cca127c4e38c511bd6564474749c79bc224c4a4a8b75041e2b0a4d1cb5f1a6e2ad42f88d0693435a2c30e91e7116e200447691a51a2e4cd2476c8ed07fe0fec6b348ed99e60fe4683486d8c364f1c2c586510d3a258c1689641018a57721ced07f1cd104ce03983eb026609d4139826306fa1cfc1ce87910fdf0ddc2b3479188e63de440c86210d2d0e7613a827304c60df439f93c70c36006c7bc88190d424cfc90e438d86ea38ba111c1c910da18743f78584826701cc1f581330cfa1cfc11183830dfe1bf41ac840501b239342b3422380e60dd4015873f07da0fac09986850cfa088c22d840d13f205540a6853f071a00dc3119361092e10c4155808904960314063869109ba23b21c6c14102aa053414d8791080a031406c80891c9a10c214dc0cf053602644e142238b3204ce111838306b60d6437e86f90dfe00ac03983eb0e7e0c44099838d0d1e481c39f82ad0ace16dc40c80570cb6199c0c281a4871b19dc0ce92dd073a101402b9643058104ce039873f07d6088c1c186fd0df21bfc188835b06b200ac1f689a3080a035429f85670b36268440c817d00ae04cc1c649a380e61cfc33b802b07d614fc11183830dfe0d641ad86fd0df20c4410689a1026710342b3859b1032015c1a08f63151a04ca1a0c59b068126862b3859b103205b402b8f15068305f406b952c84472684111424181b2031c8b9834104820b024d0c07306ea38bc34785650339243e7a795cd090e4f62485d641058123c668a8ae1186e2bf46fc408586b6242a039c08500e656723cecf8f223a430c533901680e702143ce963d00e51e7604288f10f3a0d6c011890b83be079494980c3101523c60a980848f470364828479f8c1e192ca2f862a8e3736dc70783f51aa51a5e7db80d908091a4606280c70d910a6e06786970d22032c14d4693a6de0792330c62110e91876a9e879f07fe33d46b443879f46472425191ca810b02142d48386891f36f47718e131dce57d476f4479a3aa2c521cec19d0d4e20641884387810a0e1c2d79194870f02140a68a4f04ea09342cd8bdb1e561174a4e915287032a545518aa7152e2a4c49f8d1c86ff2c94590922b163d0dde37d942b0b150cce06786c12c050a568ca88cb15c629b4a4a8abc826f10343494085810a1a2c04285ab0b4a3e82059cd5f02c63aba042c0b31f2254cc07c808504da04da042c0b3010a0adc1bf4119ab9a3d3a042c0b3271e02cc7c886ff01f600aca9986f9017e02143c586fd0232165456b80f906ee031485a80c3018e165414a84510bee182c39d86a0852b15942ca95e12b9a09f403ad63b00e909f651b8de107ea3ca2059c1190b4e046405980c9017e03342ca85f704fa04f439d839c84fb00ac05980bf019600bc14a82750cee1a0c13e4295816600c4066802b081a02fc30e81190b2a124c2b2820d0e36150c25e4209a842416c1098136816702cc015811915b6169c23c820d0d1e09b414a879d0b2a295c2b2945906b234141ad802b081a1aa40de87410a36181c25e82090cc2123c19940b3823200ac2ca85a701660e1c1c08f2b049a09d41ad845d03021034478968b0f462c32478cbdb293a1f7a059c0b30e371eb408c40b38aca02cc1e6c275033902ce0a080b306ee098c126802b0232169c106859514ae15942b08155019e1c0438187251ee612f428b83cd02da312c73995911bc10f362068f63039235bc38d85cb07991c6ea4e872908c222dc51b8de11e5229a45d640b3823202cc1bf47198a3612f2059c5a702aa0d64347878b0dfa1be4015820d0b2a295c2b285610282103405987190e36031407e82d10cc223c40b6963b189523c62068f6318723be404e818d2afe1284890471ba0b6150c06c82d113451c6601584bd08a2123c33083110cce1cec6bf41198056046405f94f31f221a4ea6e80cd019217cc3498f63148a26844e789c713b51a4e48785c112151876a6e8095012e3c540b68ff311e117163449194892b16648ca41b78e3206da22dc1c90b8a1724ad2915a871b10344368f63142d046608c838d04da19ec966438d82321aa401596690e6a1d6219ec4952a5e29bc06c8e548233046415b861d0d4a29642db861d0b32046413182731db6188401a8275005608340de88750d26136c22880b3067a0e0438d86f92b060e3219ec263005609d42cc820d0d4a00d4139858b06ee116c062833d05a203fc4d8c6d9138521d635292290d351ec640c9229072d116e310857b0aca116c25e84db0a81187608c826304e63b6c2c5861d04e6) (ReplayFast.packedGroup 6 0x1d403983d10056072435496690b4a1d620e4c209296601d40158073079e09140e48295164e3b946e48e1f1ac202bc336845d169e2faa14ac02b00e60824a5983cf00ea09140e48315067a0a5492b90ed015e428445c88c308ba203c4138b4f083603b49638333245e265c0e38b6a86672b341078b80862b344c6b98adf060e165c6fb41c980e60f3c015872b117222fc45b88c311021dc48f4882706660c54307862908ba2d3c99a816d868230e40b68a0903910d0620d841d063a2a9c1078b42862b35bc18a433380564e0c79f8d6f015e139447642958b2e2bda122d4b30b0a0a541228332852b52cc7a88294848b0d0439588c3104e09121a0cd7115ba344418385971be90cf61fc83fb19fd0cce6e08d591a3a385a18ace15283631aa14ace1b18de3bac2c2941a848b106c18e8c0d1a3a308a104c67f00e9065676485c31d1d06162d29194829f2e0c2e58d9680eb01cc1e880750d1d04e6537938b0d35027635495ba810b437c540407580e60afc03a809d010a09b41f68195070a1aa4b34835b0dfa1be41a186ff005601cc1e8820d081a053c1e782bb055256ec2ca82c3255e091428d8607027206040d386b1030a5a2c1c390ff0412059c749852121ad082669e87471e86233c290880f07c6365a0c2cbdb0e5a22e445b880f23d22004104861d030a0f846cc80711b910616476938900e206141ff8dac841347b41f18da515a25384681419582a60272042c14f013a0fb403982b502a602141c2414f969e0272059ce871d8102760158073056a0a5420683d1029e5a2c03a8595041a0aa415d863f079e06542af8f7926c23dec0c083150d62194432b86590d8e0d0c1b7809d0d5259a4add8607058602cc10490ff070d02ceb4582811a7a1d1c7a188cf0a42203c1ed8d96813b5a2c206950b216a23c404e8167016634f43a38f4311a214844028d971a6e0e7457f43158abe186c2ca82450df20e1439f873d07d6505434e82d101b247ec1c642458c3604e433841958c36159c0ca86f70aae156439f818107961ac42b88431062a145c0b380b31a7a3d0a0a7c0750b2a00ac03983d1079e19940a74185a632342a0a7c07300560ad414a83330abe00ac39788c3104e01d42ca824500e60f3c7bc81810056186c15a82a9057618fc1c286f9027219c48f686c7029e1aa40c295ba829f1cbc45b8801029e230c413840d2a1642d420d809d22320c7490c41398c361964903942307961a8c06c813886671cbc4618827032a09161f58244852b01cc15a807500560f441e7837106f20834206859514ae15842b2861b0ca259ec32e83332d1610c428d86a9062a5a2c14a43338666535c0c2c2c303090cce39788c3104e09f412240b381662c9218ad0d11e66128486942ad96da172c69b429598962c347948e731bc2058cac885211759059e7598167165109166258e73283637820c2cf29146e24c46f0416782c6358a09cc6a9216901d603983d100ea1a3a042c3ed048a021203ac073079e0f4403a836f1c5e16da03ac073056a0aa401583d1079e01d447d85b7030a543c0a981392c7a059c1a186f90dfa0a5473f409da15a027495690b8852b1cbc45c880f03be069c1ee8dfb23da0914449418582a616dc48c968b02a6059c37c81392c7a061447c824580ba07920c2c6b105663d2c2e786130e3604de6fd85c71bda0fd469c40758c7e46548ad915116ca34746d3407380e616b403a413394de0cf401b866080e704cc03a814d0d0601cc2cd83eb005604dc7bd93611ef216bc33d8725062a1bf41b987b10046015c0d2850b030904de0a682ad06b2537415b81a480eb04cc345813708ba01d42b18133005601cc20683eb07da1cf434486831ef2553c1228595052a130c93d810c862b23bc1c142958b2a0604a8585f90f3a06f47f9424580ea04dc09986830056158c344845d2a9e3de420685b7052a4bdc122817d0186043214ac1330d1201cc03a81370d063dec99c85b700560fac2b1845d2a9e3de49b083ed0e7e0a542e78315070609cc06787b0862b1be437e831114de0d047a54245a5ee58e42c1817d01ae54b43dc413780ea158c3c540758aca01d42ca80730b4e1cfc09985a502aa05041ba873d026e58fc15e80890dce02fc2b08332826f158c03a859500e6169c392802b0e7e0fb409985a506fa1a0c106815502820dd4206827d0ac204dc38089c30132033a09bc68b0db6271c1608315048a0a6203ac07302661a2c344802b06fa0fb40aa814106ea10341f5845b2d1604dc94a963f057a022405f80c3019e0bf42db85610af61c042c08074826f00ac099868900e6116cb45868b06fa1a0c106815502820dd42b1840d07d61cfc09b80cf0dc5116e015813300e61a2c1f6873d0e7e21b4b1f82bd0dce1ac422d840f22a121b6015807302661a241be86830d1608340aa814106ea158c20683eb0e7e04dc067886d0dc7271c4e1869b12c629bc16086e30861271e36c84310af652a2436c155028200ac0398137019e158c099868906fa1a0c345820d2bb222fc44294b307d61cfc2c28d6f0c1e21b44e1869b12c629bc16086e3097921b635886db2b1e193234bc0570111158e33d81328523238414d869682670a442628132852304cc2d582910ac61e2e1ac856704c609cc1bb456380e60a4409983750e7e165c0aa81410ac21c94380829b8c46)) (q (ReplayFast.packedGroup 6 0xa6ca8b87df0d561c9c39488c3104e22fc3b88e731bc2312ca9c86b11386089c161868f035257042d292b4835309644618827117e1dc445c87e7063a477c2cf95c105be03bc0e884e9014620743c741238b2e048a0afd5f50d6654e4610414f8d6654e209bc67f101902f61dd8074816f0d341fa94da813b13948ef407580ea1a0c015809d00ea02f4352908d04f9027605e807515b604dc03a80bd0ea602741bd80b6813b01d405e809d211a01d41f680bd0b4a16540a98b4f03ca3de4af1890e813b01cc1e88137055a057c04e8073026e01d405e83d10d4a053c9af834d0e2217e4107841d076e3ffcadc88211046207c91e81a903561404440880f100a47a49179023058617944c588731d8218a44f084410aa5057e05e807502be0fb43d6415f80e60f3c1e88399026f01d405e87530b6a01d405e86a5211a027403983cf0cf604dc0af8abd1aba2dbc997925682bf071c0af81cb0cd62d0c5f3925721da22e494f88c2839719ac5f2415f9522057c59141c795a219ac5c2413780ea02f4352908d1e5200ac03983d1079e01d405e809d0d4a423433d8137296617e41a681c720660c1c81b866b0fbe347492b860f1172539446589e10b7a14040898870838f185c57d815fa4ae22e45cd9494826f04dc5578b59041e428209bc6a50ea604dc0af9495041e2dfc92b88b9116e230c44091e9104e26f429b8b751fa208320afc66b16f904de53e85cb1585027605e80750d4a423409b802b00e60f4404e4137817a01d401586a5211a4cd403a80bd00561a948468b5b005601d405e86a5211a04dc819903702be4b0c5c6415f805601cc03a80bd0d4a04dc8199037081a071c0e587ad06f2411209bd08d268902f6015813700ea02f4b4782c305a601cc1e8802b0d960f3c10482451dba36d46a88a5d1c1a2c5c530871123ba0d3487588111026203c40288d710420e4c9208fad083a057c2808326848b082403a80bd2d1e0b0c015824504d636dc4988d5284d700ac03a80bd2d1e0b0c104824505a61b2c465840f248e140445c88c3101e209c20e841b01da0c943f6826b12620f7c4d4844484d733e44e489cd22d509167078d6d1a1a1c14918420980e60f4410480bd00ea5a3c161807300560f3c92785fd24ba5254498821b15a102f601580bd026f04dc38d9651259d04de09b85c711d902f603983d1017a39fa104c5c70b8239d205ec0bd0d1601d205ec07307a200ac10494b30e5a22e444080bd00ea1a941e7820d02660914135826d04f23a047e88ed684f301cc1e894b30e5a22e444083ed079e232c2e78153054224647a6426d8b8e548c5808979158509ae39688b9110200ac13585c71fa2382a135c02b23c6379a122d4b30e5a230c41388b710022adc76988cb081e140451f841d083607bc07691911b66294452a8e790b8656aa104c67b00e907262e38dde82db56946fe40bd80e60f440158075079e19ec05e919482732dd46b385f1158502f6a5980bd0e5622e4461915b146e2d947388c4b101e209c47a90ec8183191c8c940bd951235bc55b9495195d02de03983d1050102766f585cb172d01d603a802b00e60f441e78677013a02dc7748b251c3a357c7778dc70e1a02f410781c8817b58b4adc88210d62203c8148732816f0274015840d00e601d413a82bf0cee0f3ca59872b1172230c4078827016e2c9c6e48e1f1ac20fd4a4a91dd069a106c10b94db258e06347b240b7805601cc03a867729661cac45c880f013a103434383cd0c2a1a9c09c82bb08ba0f3c05b833d081e1ac439982c304d60cf4850833323ba2ae42f88b6a816f1cac45b880123d222fc4228dd91c2e344c6b989ef15be27c4a7283ff24820d3405b83910c8e129c05e918e813b00ac20680750d0e19dc1e686150d4e04e403982bf05520aec22e83d1079e05b4b4580c11cba372c7768b291c42358c1a68715048a31d404e82c307b620444078805108620841c9841d031a12b42908e92818300ac03983d102da5a2c20680750d0e19dc1e686150d4e04e415f82a905760f3c104826b0aca09e40608245863a564420d91591f06463c41280eb09461dc44749538818331b45a086b301810826b458ddb1c321acc79f88d30ee253ec6f5416d80ea09ac1228209005601cc03a867729661cac4618827079a0f3c2b2827902d90916104802b00e601d433b83cd079e09ac122425d8156103a122d4b30e56230c41388b723d222fc3b8856504f2091418e9539260657543598cfc848b30e41c08f3f0be22cf2104c02b00ea09ac6f041c984d62fa209ec1d5262d030609e8abb0182304209ec3fb0dca41cc469820f0ee254e455240c1841e030203ac20900ea00ac03983d1079e0724122826d07d61aa409e846f0309091624e8363048a2c9470e8d5f1b8e169476c859712663aba122d68b048a372c7768a771dce31d45398e211ac6183c18e95910e2a43ac20d82c51042220440789e128c6565c81b844104b21394089882a848b5a2c14a8245062a0d0438686b31e7e183c4eb88cf11a2234c7a1888111161dc4acb864d0c9654e402784e50456064412e87cf105d0d066ad8c6d069a0c7498195511042203c1ee85b91d890c566e18c270d663cfc9109538848b123c6de824518d10a5670c8e131a2a30dc6ba86b31e7e275c1a688cf11a6203c3b8937b07b5091665688d68393) (q (ReplayFast.packedGroup 6 0xddc01c813f0b6e4b4c1e081a707e6068c0aa874a84e71a9c3418615033a393406c917301ae031c7da8275247224a2135c09d0c2a067423595d108e21b4ca8b868302be11b4135415582aa1d22135d151041b083431a86b31ce108363558729117e1dc430984b302b21b3c0388532834722e445f880f108a068c5168da51b1237146cc91d91b6d068e65a8ce919a233148ec8ce282bf057c04e417197ce2fac5d58bc91776148423f89b682bf0efc35386770d06067423895d108d61b4c3ab87412422185413a8e4d0282057c06b8033084616a496f415f877e09d472682c1018e2e3a04ec1a326aa0274393819d08e211ac30a95d1041a0fbc0af80390cee54ec0b8424b9a0e31e46798fa91a71068e0ce809d034618541f786af0aca1e6c161870b0e5622e4407827d2ca60d34ad083e083a357249ad41a38346067430a86a70e160274341872b04d60e3c33b824b025239340e8814101b2031c06b946128023ed40ee41a3813a068c0ce86150d4e19dc1258e4d03a2050406c80c701ae51847da940129a509ae385872b116e47a445f87711172203c01286870cee0a041358273194a2ffc146ccc5247632d2140cced04e6324213ec20d0d5e02741f786830e4e067430a879b212a0b0c13e86771c9a035c78381290bd251fc0b8427d8d5e1c2c39488c3104e22dc8f488b9101e009413e867704d6420c652893f193d09f66508931192109e66b38d651ad2582c6b84273a9ca02ac917426b992a323c3728c8283471a9c0d1422581f20c0a04ec09d044a1abc33b8f470d0618540ce941f018e3932131c6af24210906292824084971a9c30a91db25ba0a348b942419c9e14847404225a2260836393819d0d0619dc353861503a205c20bcc419044902760bc86a7013a049439386830b2a4dda04ec19d08d64d345ed82c3013905e633b868302f20674353861503a108265c085cb1b290746726814101b2091c8b9407984563efc03c41c78d9e54e499641a997f62cfc60792e515450616a7d87612a7226ca0bcc6a70e4e00941f893770c2a067439381718abe26820afc2cd2681055625b86b30965053660c85cb165d0526166879a826f1c2485f40bda4de4afc16440758c360f2a039c70b069a5362015c67522d9009601280730e3e00ac03a83bb06ae0a5c1d780bd29e600941ab83bb052e43740bc8155141502f6012807300ea0d5c1dd924b288e1cfc1318273113901ce012867d017a0094015807300ea0d5c390829721ba3dd40ba94f30822052406c8317026d01ce03980bd25fe09ac039c5a900ea00943908357017a0a5c1d790dd040619dc4ec963100ca187c016801f0481009605e8025122e01ca099c0bf0111009609980250b2a1252099c133004a1a340c24141880a03647264133804a05c40d486a50d1204cc1be944d232904ce05e807324861cf42ae81a90d1205c40aa802b029a05040af80cf06ae082401c87b110ea136c2db81c703a2281c15580bd00e6157435281330979071e106838d05a209e40e342098d121a9401b828f04960b3c10486d90db616dc1608279823202220d4c17102aa00ac05e8073029a05040af80cf0aba06a41ab827d04c60ddc13c870084fb01cc1ab855d24861cfc13a89d904f31c743474275851e0a4c2024171817a01cc2ae81a92496511c39f826304e61e2c0b8879084db1bec310957c84d700948ca425587ca172c9914245aa925592120c5a516c1089e34e869f0c421372012c0250aba01d20e5ca8d15d900960128677004a01d40d4c2750776511c0a682750776511c84883cd0d0e185403086832ba21cfc015846b1a0a393406380890481027639488b9101e3ca451b91dd1bc1009604e867b004a098c1398075017a072c11381a9013a1a94393824502e21fbc1be917a848b1a2c04e422784e6098c1ab802b0e460b8c1d983af0c4205e4a79866883970a7c01241a9804a09cc131809d029a16b43f7817188e63de440c8660804b01d405e944706ae0d8c0b881550282545c01280ce82e305c403a80bd288e02743528357005605540a0815f019e072c0e8820d006e06a2106c66f1216071a0e8c6a512c626c20e5c075017a511c0a08155005605c40af80cf06ae4fdc921873d013a1a9436181cb006e0a3c10486b103a2169436d86bb0581082634d84dd01ae104496f41cb80ea02f4a23814102aa00ac0b8815f019e490c39e809d0d860d5c9fb86a5007221d4168844b08a2270c35881cb038e07442d286ba83a31aac3938729116e47a46d392711bc20fe43a541cb8d160aac25e8a06838f1a94b1882c10dea1b6c34e4171817a05c403a41a990b61b6434d4171829a511a0afc0c929e650ac0bf83b08247275c4f58254813b01d41ab80bd013a1c8414b861b0e024da40a6924b26721cfc9e3409d817a01d40d48263005609cc1268a2b06ae05c40918141013a545c0678595131902766f086ab0e5222dc8f488bf0ee222e4440809d02be5a4204ec62f28c639cc625809d20c5048e0b8824d1456492c39f87ef08ba0a4409186ab0e5222e445f88b711021dc48f4862f2d22057c6574123824649320b8c37714560d5c0a6924b0e7e1fbc148817125a606ec06a81ff076210120afc1c702be36ec5f1930d1639071e5f08db916363f2c75441ab8b4a1a3a0d4c07524861cfc05e94470282055451583570056) (ReplayFast.packedGroup 6 0x52521b8c5cb035234d45ad8b2d29f61aa4358869d16b20b0c7d4436fa0de0d14af6944b2baa0fec509921f0d6a07e48c9949486c71fe422e86270aee4924457834519e506ae0a08727035506160c28de6867b0c549404139a48e22e43fc93430b520cf2060c1a9004a030409c835b998a34e46f68bbb1b321c2c1a283f5292a1ddc0e1925082730504345815b0cf6118405785cb17cd03062d49247116e200445c880f0352103438286a50ea6009439383d706b623b48a188cb081e1a2c33d85010d620d8c19a8a6323061b9c09291d10272268c8ce834d245e4b841c8911d012207a40604363835241da1adc1a9004a491c45c88810d4a05042e587410d1619ec1f8815b024a3f445e18b6915160c1c5bf41a98352105c4918bae86b33e1459a43338c1e4d2218bc5212a220c1639082970d62497c25341a9835205043ef4295877e0a5c7e995f92d8506a614a81a902821c9c18b85a506090c5e19983171f0a314c2e58b42862f06a44d7831686831acc8824333835226bc3784305877e0cc4182956105810c169559364852b05043ef8333035226bc2ca867b060a16943558341052a50fa1a0d3430ec20d046278a3302990d0692388b911024d0c2e58fd116790cce0d489af0b2a0c142d2831719a21c24394867b052a22e2182c3bf1de509ae2d2815a835316a40a087df04d606a419395ef02823e142ca8bdb06661cac45c88b711021fe4916833d0b4a0c140ad433d9536301c9728b34860b172ca88807114f22cb459b86ed0dde058c18287430ae90cce6098b4326a22a9a193c0250de106a601295ef03510c962d28324835357a493c943f0ff226b40d4432588c2056a18bd2471172312c4d686f084d719ec13583e70d16034496683e70d5a0cec3ab842108690a462cd829084f31a9c13c42e38b824ad216fc13f1199043e034810e858b00949c642ad898e2422150c0ef24010a462d7909884f30364495404181d20102135c14104f21a2c148802504d50a5644082a08523454ca5987291172220414a829084f305042d280250fbe52cc39488b9110209e4150c2a1135a0a42150ccc519d23f4465a4295a9661ca445c802505290a466378291188d0a564d6914e85233f44629427998961f7c9a186f084d7454c6259343229d006e22e801a81631f1c10680b084bb172c5ab41719656172c5fa414f84d609020a4d62108b1050633b809d833a11740a78149013a009434181c708da1aac39588b9117e203c422814126820b0c2b285e9034e05c4a17825d132e0a420b8c6ab0e5622fc42295ff0e5622fc4228279116e48b445c880f052a05c42e18d7d1b561acc03841719b2636340b885df1f190a566d08dc11b0a3b546d641418c2a1a0c0ce86a7052a00cc0a04295829e1854341819d0d4e159472680c701ae5004afb427984f235ca148c31719d9097664d82c5192d071eae8819d20120a020c2cbb51186209c45c880f0ff2364c96d8cbe82e332dc96a8d8a829f05c48a88171013a1854ae8819d08d611c436995170d560524341872b116e47a4236845d004a053c0c2858b007218d48ad81c704ba388c71395451c55097630a95170e5622dc8f4915b038e22fc3b888b9101e574412e829502764b4c14881a725aa363caa28d92838f1cac45f88450b8e172c19282e32c162f620a7c6ab0e5622fc3b888450542053c31a915b0fd6582c35981c682e3027430a95d1033a11ac23886d32a2e1aac341872b117e2114236845d004a0ab40b885a905be0c5c2e58d992cce2c0218bccc5196a33a4b058cd085bf33b459396671b910ab604e86152ba2067423584710da6545c35581490d061cac4618827116e47a445c880f0ff211b422e80250b52097415682df062e0c946bc95f51c550c9639588b723d2172c87495f516e50c5e6c292db174d0b7e6598c852bea32c2156cad3192e3594b338b8684bb0ab439588c3104e22dc8f488bf110a211445c880f0ff2097416f8315062e364c65f92db17690c5e23f95f51e3a321c5ba8ac30dde599218acd9519824b6c5db42df9ace0b149768ad484bb0ab439588bf108a22e440782df062a172c5bf825d16a50c56b0583151ece09761a3825c862b32444418b5485bf0b1416f960b04f22b74b338b9285bf2e5456f96671ae50ab639588b723d222fc3b882df052a26cc6bd95f51c710a56156829505c714842e594eb17850b7e6d08bc5199a599c5834185851e4c520a7c72b117e1dc416f81851c5a30ec0a78e2a830b1cac45f8771136a061435990e885bf37646e68dd70d660612162cca11932582c64f42a18d561cac45f8771054230f471d8e39029e373a150c6ab0e5622fc3b882ad0542399c624814f1cc90a8615085cb24762f12156cdf71bea272c6ef42a1966e172c62442959cca57d46c54291a28232ea12ed60907f20972140c47108d622d213ec15103c909ce120840904d74a0c0aacfc902a909061f48f3c836b0a940da420d8eae182c2ca95cc8347202401c86ff0922164a0afc19f0d2505566918982829319dc04e8615033a11acae884710da6545c236815f0d4e1a0c726814901b2031c06b8319066245cca0081551f6a534a0aac6ab0e5222fc3b886350daa08341208ba8829302741df86830c2a067423595d108e21b4ca8b846d02be117435380250e4e1aac39488b723d209ac1f482730292)))) (q (q (ReplayFast.packedGroup 6 0x2c41df8409080e0f3434780db01f60462058c409080e0efc1dd875720760f34110868f01b614f405880fe879f00cc00f827e852b09f43ab83bf042a10bc19d83cf0e420a5c14a8fd32bf2182c82d817e896f458427e9166879f0efc21783bb86761a3a13ec5b7042b169c1df8751079e08541c8911323ea41c425983e908120efc38e86a904fa0eec16044b3811204347234215877e1d441528215222512b62f68f1516063e6489390fd1e0241b21e7c3bf079e444a24ac5110c151246357861904d218f2247c271038d0bee3a882fa88f3143430540db81b614d42ce8f4e88e30adc31e446f8d0a0952218c15700ca00cc218446d8d4e425222dd3830bf63dfa218c27510ce1012214c61522e51096475856688431c742cc837107220fc613f8a2f226909f638e859906e209fc482827c86f31c841bc43e58b924e421f1c5390a910f86204817b07590f2630d86c501b60f2433843d18afa4eea1ddc3bb054a2cec75d83b2879f1d441c983e9084a0e721e6c73b0e7e10e21e5c3e906620ce41dd85492506045c68d947c853b054414e856687770cc419c93d908510ede1d88274873b57eca534399880226aa1c9c3e9081210ca093c35d051e08fca63812684e71d5c227907104e50e4638e838f8df61bfc4ec438d88c2221c7e84387a9ea54e21c2cc4704ae32d21c1c7530a6a421437343818e7e1a72177cf551ffa442c89582ef22590df623c8ed91d4a39621bdc05f04fd0de686e81152c610dde1ae883c86eb1c1483a40a9815209f200dc01b0c5d0dce354807485f3026417c437180660d74147963086df1fe44078196829f00940a7436b897219c21adc755213d0d663b28432862b15242b342fb866209ae1f483d30871065e9798fd71459053e0a79271062a0bec16981970b8e1704696826b1b190bee0cb85c718f2321c1ac8f2484d7491c45b88011172203c1b54197829e491c45b88011172203c18a82d3032e09ac697836b1b1d09ae135814f062a0bec1ad436b87fe28cc6ea93ac85f7491c45f8771117221444408705082e05340e086250d520bec0ad84612a221484a7d949d0c1a263c358929109a61a6a17dc937029a0bec126826f04c2527422e836a85f70534354893706620fa49b282fb01520b34262836b8b161c9c2b38597027e033c1b0870102ca1c921add4071cf9065e0a7826b062a0b4c6708c7d248e22dc40088b9101e1c1464583ff069a065a1acc5d50b8e32e218ac14f03a349fc7c281d0829f16940a7833104d6053472992cb062a081c7b5433d8bbe32da0a7c5a5029a1d5c135814f067209040aa820106d5055612081551015053e0a6826b1ca60c541038415018a053a18ad2cb0eae59d41b588a484d7180c0a6425d8c1e44120cbd22f127e4ab41c8414d804a1bc4060cbcb00f7009403d81412d2201ec0a080c10352379465e8bb3248e061484440c180f60504b4880c1028201ec0a685cb17821c2439588b723d22f045be8d211799061645c88c30ff2203c41392da82e30b0c1b7414d80f6050498240c183520504657807b804a06a4060807b22a2491c45c88c3229e456c6d387f9101e209c1fc92db0bfa2ec203dc0c100f633145dd8d99068e053438485951cd50536928812f240901ee2d481a9018209ac19e814d248e230c41388c10ee622fc3b888b9101e1fe4440870504ba4b6c36e89c11586096c129820f025e4944377807b0c520c5491285950b4a362c6bc81970bce2e44252815d0d6a1b3a03dc9c1248e23043b988b9110206a43d681251b161a2c6bc867b032e179c5c8807b030a057435b9104829b491c46188271172203c3fc83f10f5a0c541ac817125b605321acd2471186209c9a1831d2606321a19ecc991ace3e9409785a915a909ae92388b723d222e4440870503522e245a5826b0d522dd41ad939d0c5109ae1ac8b4a84bb321c9868aa881830094060424b825e53ba060c6f1049609741358a33067a03048a891f31f520fe4161840f06df1ac4a6b40c18b4a03021b1c61b117503061358a330b961aa406085950e5e22e445b888123d218a4374835b17ce1c8414b867b00ea48643588071173d0d6e7d483f91c490cf623089650b4a281a135c5cb0b8e1aa40608b8516f6491c45f877104d602bc5bf8721052e16542d2867b16e601d41928b8084d711842d28b7284bb09747c28c4a84bb092c0d483f104d6097438285cb07f2453c0b894c30f5a2d52135c5cb1689092e0d480c1049609ac35485cb22b62d1c5198b930e420a5c99a8595248e169445f867b136601d43b89281064b1ac4a7d426b8b962dc2125c1a90b962d1c7c28b3083570b0cb0440c181822d9438581a922b600948a781ab0dba3e1439588b9116e203c1b18801015e3f3c6d341ab83520304012914f0b8e172c5b2915b0e163e1439588b9116e203c4008b7b027359f45198fcc8183030413581ab0c7e0094193813903520d6a09cc1a90dba1c149238139117222dc46186a911021fe440791e910020d8c41388ed067a18a4377898b05860f6c1258d6713820dba135c1ab004a09ac382870b234909ae2e581a90de2186c0a0872b117222dc4408801064a18a4377925104d646942ca85a917322f24548907f170909ae36e825b1f0a17e40a0826b0e5622dc40088bf0ee2170c2e581a906e22f44290898f1bc2512c1fd832106a2) (q (ReplayFast.packedGroup 6 0x5dc341867703761a9c1ae9659059e5284132827f008209d62f6827484ff17b44c391fb04eb02741f141bb877e1a0c33b86a70c2a10142039643085d05de3538615077e1a0c0bb83770cee10120dad5d10d0e009406d81c711aa136c14f80252ba2036c1df86830cee06d41f08815075a0efc30a93bb085d06d620386a70c2a0efc01b8ead080a0e7c0dd4175a78a12248d7864722bd00be01285a9005e165406d402f8b5205d43ab8025003a00b401894df2ba2055c0da8275005e1a2c4c48473071509d61f39632805f1d5c0ba94df2ba2007401285a9005a055c0da802f080e09fc13a85a501360264351801d005a055cae8826c84eb03341df86c90cfe04cc32d41b5812a025c1df802506760cc42118ff112862534490891d12a6095c9a1893d12a219f44a441758eae0efc6218f610b2a0ec4a2283c10e7e0cec19681b504ea05d440a82131caa23dc23c4213842642120dac099013606d435043b1877e009406d802d019205fc1d88fd3285509d61df902b07623f4c13a43e38ba20df48de43cd8a024cf43a1881a87973eac97943bb8b320e421d1c41312ed0e461c883a287670e748374391876638dc34183b31c6e1a145248e3b1c7e38f41c88e39248e22dc8f488bf0ee21acc20783f327660eec6e78fdb08b60c647298e3487770eec71f43c984e205021ddcd7b07224ecc1d98e37068e0fe41dd8f890e8e093446788d7101e209c1bf960926062e74161831905aa30f435788e487770ecc71b83911c721ac43598e3b0e660b0c3408fa91c790ece1c88e391c7e4ecc6bd83b307920eec71d43c987f20d1c3078f3f20e6058446788d70c0222043fc880f115e0dfc31492f325aa042422084e50b761da42e643bb93fa28041c88e391c7e4ecc6bd83b3076e1a2471e43b787f242dc7c2840f11961dbc07681ef0d66422a1d9cd7b068e0e443128e3f276638e450089fd1b9e0ecc71e822d0e56538c9a188b9117e093461e83bf101e1dc41f383991c7643843318a5e87333e3435986cf081e0e649c343b39af60d1c1c88e39143e095c3f98c3c874f095c97587fd10ee518a0d0c9ad03410e4633e83908747009465443919c7e0ecc71d83a305a60e443588a0113fa38f43829387081e184c39581fb117e1dc436783a713550ece3608390874f0fe46bd43a3987a009465486771c6e38fc9a1867d1c790e4633e8e3d004a32a41c88c3d0cee3e1471b439d849a05021c8c6a90cee19f471e815b0e420a5c03a438f98ee095c6024133803a04ca1bfc8270ffe204c96d43238e56491c3838e5685ef596c64b427b91da3312134c27b04d200e216cc18d29f90ac6036809309ee4aca0eecf951f3216fc7a0405b8d0608ec149801f00be016c0ee92e705a10a5606294a2852708ec012827e83571bbc0d5898a84f34ee413c94a2851f285445540e381c65b2213ec4ef09be22ca139c0f126e249aa131c7a7106615bc27e96791e2d08e6021807f29fa039c88842159122349424a4211a0963d740c5909c835f126424b80c728b90216022936680df13040ab86d313f500262db867d001216dc1c880db00de16dc25980c305ee0e72037c0db001216dc0378085042208e207fc3ef0141021638e808507de246c1d683b310d23aec0ef40858d12108410a406f81b600242db81af0d121c7407f8565098208e40378323243627ea037c5ed058214fc04284bd02b201bc52291ff01ae019211cc71d06e21a241bd82158582199c983839c81ff036c00485b701fe06be24c80d901ae10441ce40ff8d1206ba004c2d90012036c2db80ff04230fbc39a80a081ff0aac29f82970422130424b80fe842306bc24b83a31e2a02120d7c53f0bda02140d781591f3241b4106c18f224d06be2f68879259229b410681af160608445ef420da6ae3e62004c2970d1e1c74155828f00121bfc2c587af22260544042853f0bda1bec14b855f097a056413a95570e7e246a07fd2351f3902162f6853f03962c0c8de40418a121b22004c0db22260a4c14782d1052e021429f829f054a0aac2f680090aca12f40ac8f99231645f4020914a80130a4c14782d1052e159c7bc80ff2802002402e869104da1a8a07fc297052607740f28b3b1fce1cfc1db40db81621a1c058868301b602c413180ff0cee02741df8277056218cc31c863b044227cc218823881b7036c05841bb84e23c9a0d4c6a7085103fe1df80b101b6098c139846f0161036e34285b68163036c2d280b080df459c8a591c1236a01bc8d640db81621344058867f01b602c407f83bf037624ec0d484090796444a0d4c3bf06720cc41d68b3b022a06a41f481512b8906a6346919502ae017c0d440ff854a036e058868d077e036c34582c1049a27d420483f3037624ec0948065071217b407f96130d561cac7b781ae83771bdc1c740db93ea0e9c1cf828f01b6444c0a8813f0b16064a08ccf851ca103fe2f685d1148a0dfa06dc9f501620efc532840901b60fa40ef83e31275036e1df8417037612b2058c0db052a0efc058827d052e102407f87f1096603ec10640ff8eae05fc00f808901f649ea06dc295077e02c4390837104fa1d5c81d9227052e1024203821501b60ce41e440db877e1d5c81d872106e20a5c21c82210582093413f8905003e017c0bf89e71e2a3fc45478a7d1522538c53d40b1852a09f410a80b1057a) (ReplayFast.packedGroup 6 0x44fa071c55f0ca1018607b80fb20163dc403093d100c20a248b480fb221203dc80580dd0ef220a4071849d01fa093c82a82cf22ce0abc2b2915f0cb215c4537843b22c6138c27c84d6859f181436c88da81c701841449169221203dc80580dd01fa093c82a80e3096a0c448b182cf1f02459a188c0dd01ee402c884828922d2018407e824f20aa038c25a935c859f442406e80fb1ee21de403382a6857307040e28a6b21e1093e3bf87c50ef61e1c0e693af144103f60f781ed03d6459c8ae90ab0b0649f2071d1610efe1f143bc87a700c20a248b480fb1ee2019c88480f7201603f48ab80dd0186038c27b84b722c6181412785690b0642ac26a852921e1093e302927d09164574878841927bd038e3bc88330efa02349a380e322ba4554127856924fa459c13190ab03320192127c93504931a648b1406181f63dc403380f7201600f4046910901fa455c06180bf030e3bc40c7827520aa019408a85690b0e160c8b084b722ce07bc15c824f0ef21df4419934701c64f14241915d22aa457c21d83d10492018401c42b981f63dc48848ef10186061c0c7905500ca161c157c5652a050a2607d8f7101ee402c01e910901ba0a2416791670572540c157807f05df061c778818f0b06443482a42af8572458427f80fb1ee2019c07b900b011a442406e8779055e21f40f490f085730b3c8b3828922be03ec7b8806701ee402c01e91090afe12d415c920722c613ec27188c721e20abc9e842cf851203f48ab86b101f63dc403380f7201600f4046910901ba030c28081ef1e324ac43be84cb02ea540c98f82b981f6031c06181870a763bc20bacf71221241e40c38ef1031e415403285690b0e05d48b042af8ef203ec7b8806701ee402c046910901ba0abc43e81eb037e42aa157c4ff09f64584152d1fd22c50a26144916109fe03f48ab80fb1ee2019c07b900b007a023488480dd01860a941578f190efa4c7c03e81871de2019482a42afa212030c0f7934b22cd0a9688482a503de07ac8b3858321550a96144916109fe03f48ab80fb1ee2019c07b900b22123c643be807d0547159482a428981f63dc407b900b007a023488480dd095e238c2c391671de214040f7931e84ff3dc48b2917f094a4f848af4275a2123dc4778818f05fa415210ec36f119d07de36992a6838f3b142e18e8a8377039c9cd41b59efa32d20afc43f09c6213cad880a28287035c2a0846320b502d6010913281070cc404183e902bd020e0a183d306760ce4041849d016a12f419894011eb502d628380b5089e4e02041c3d306720cec0418507016a113c2a240b5a9be16c2041c0b501060f4c15e8f52816b020c1e980b5057a3e4c0a1d4df037502d605a8083036a0f4c0c381c106720cb419d8417038e07dc83e8143107220ec3e29275043a49cc0f682bd1f1d07de15e8f9b0c8e0a947b84143840e0cec196833907a606d405a81c70886020c0c381c1082e41f441c883b0f8a49d40fb821d24e607ac15e81431e6108767cb82a3055e4594a9a914883ef061c1c481f724e63e5c8df82a31f7a45920fbc38903d60a2415e8f31074a3dc20e3c1c70c8a025444c41c7a8ca14541f484330e764f1c36293c90402534c42594ae83770f4c19883390a22071c40a41438b0609fa05ac083036a0f4c9f74083836a0f4c0c381c106720cb420b807704ea050c0dd80830efe1f140fb821d03da07a405a90f9233e025c9ed86450a2246ec2c191b111d209fc1d29162816b061c1e982750376020c3bf87c5082e07040fb80b50bf208740f481ed0ef24a2c419814306620ae449a85690bd90ae62fc807707a6160c13f83890bea14448ce90f7074a0ea44b790af22c249bc8bc41f787a606d4891818707a609d40dd80830ef61e1c0e081f729220ae41678515102a02547fd42cf87a644a215cc1c1030e0f4c13a81bb01061dec3c381f729220ae48908ffb0a22025440a42b987a623a4152910884ff4f0c15c41f787a644920a1c07707a60cc419c81a5028607dc07380df01d64a4c80241f787a601dc0d28275036a061c0e0833901061dec3c381f704fe0b3c04b81d5102a1914188851122460bbca48912485df400447482a51ff10b3e13f81f7030e020c3bd87870ef206d40e082cf11320ddc1cf838b05dd0e7e87794911fdd0e2e188806703e250921bbc3d322450b3e1e98077034a050c1988339252509fe0c380830efe1f141e981c1082e08747f081e9210e061c041877f0f8a070420b8fe103ee1dec3c383d300ee069413a81b50672025c0ea88150c8a1444864827f1fda3fa447482a51fb909fe01e80a309c2432a0fbc18701061dfc3e2877b0f0e0f4c03b81a504ea06d40e08417089e17cc288851504fe1ed40ea81f71fc207b47f290d52922435a0fbc2cf03ee426c177d09d29223f62167c077054a0bba13fc3d304ea113c2f9851509da061c041877f0f8a1dec3c3877900ee06940da81c1082e087413f81d5059e0c4689d9007007a523c89e42cf80ce3f04a12900284ff0f4c19c8077034a050c1988f2e84eb01dc1e983310672071e10082051b023cba0ddc0e701d644920dac3e906620ce404d850d102a080479e4177836a123c0bb41b582ee1a0c343867704e21a1401783bf0a7e09d20bbc6870d4e1854ae8802502ee036c3919009038e23542ad81b5062105de342802f077e))) (q (ReplayFast.packedGroup 6 0x3c3e2926d22aa091c07c811f018603140c3818f04ea41541ab805905a2029c0ab400f8002402c07c80f522ae03cc0089167221207bc03091650bfe000c06e80c3115a087c20c818722ba0e8413a40018022459c884806122ca17fc27980fd01ba0234052852b10aa214c3c380c70146000400740c7818e415488480c30571031e03091650022459c88485ff09e603f406e8045039a075c8af80c72b66028a063c06122ca031c270952d22c5075e27395b31e1503e603091650022459c88485ff01e603748558ef1114e1f0c3be80f880230044ae640e383da07ac8ae8a5b215500460eb80110afe4582008c0e322be03cc805804900c24594273856924b220d43c3801083af15a4071915f00c245947b8857f22c2010c22a40e380c2459407184f111c6458207ccf7101fa4c9a071c5690afe160c85580e322c203f406e910903d61d72071d10903120a8a052c06109d24592008c0f3201609248844003800600448b080e320160a94052915f00c2459427380f922ae03f40eb916912fa21543c3824e83af01b4030916509e2139c0eb915d01fa03743d295cd0bf215a4295920324b1075e88480f922ae02349a38785049d0296071900b00c2459400182a1054a131c07c915701c6402c03091650022458407e82b3227e02943c7885d12fa075c8b442b3854a000cae684c700ae16042bc844d08161c02152c0e3201600448b08f71054a01848b284f101fa037415991f085df15a492c42b3807a1dec3c1878710ba028c2e4852a854b000c071900b00c24594270916309ce42c48af42a189c209fe8589162849303740618a2104fe028a071c00301fa03cc7b8910905124c9c0309165000600448b080f31ee2442412480f522ae13c407e80dd018e1de43c087830fea217407185310bf24c6c9ff915c849315a42c183292155038e001801101e60a24124915f221203d48ab806122ca4584278806d01fa1b2c3669169098a0a848ae80e327310a861f98419268e10bc4ef4249a21203d48ab80f31ee201848b2916109e201b407e80dd0086504c03f863f0ef21e0c3be882910ba0a8436586cd22d24e648ae81ed2d92499c1249154854301848b2883324b215a488480f522ae13c403680fd01ba28e429891630bf2122c878808f03d205ba144d10905de3dc2008c003018e15fc25c8f7728dd000e001806122ca002e8b385ff2211000e8b3800b22c2000c805910900220234036806122ca13cc07e80dd03de003c959879310a60a8495e852b1ee2138427380f922c6457c8ab805709920a22150c07701fa01848b280c325621df483c81871de2063c82a80650ad249640bac56522bd00468b4801122ae03e40368f71221207bc046806122ca13cc07e80dd0186003c9598779256241e40c790550aca05d2008c08d00da01848b280fd0d9a0a84884400380164584036916701fa01848b280f522ae44240019163012600448b486cd054100468b39163012644240f780f31ee201b4030916501fa22f400882a0810f0bac31d8292802318fc3658690800744240f780f522ae01b4030916509e603f406e8003127245a434c91552d9200449588086802303d48ab806d01ba004421e879322be4af402e84c50511021e07e806122ca03d48ab893922d213cc06e85310d9603cc7b8888f0c7e1a42001d10901e63dc4036806122ca13cc07e80dd10ae214c958800f0006111400881871de243c424185691675002e030916522ce13cc005900b01e603d48ab80871ee2019c884806122ca13cc07e80dd10a6000c22281871de243c42c38b3a8007019c42b88530efa003c001807e810f03f4030916501ba14c449c86cb22d21964348400b80c245948b384f301fa0374046800b215601a40fc82a480174424046806122ca459c27982b30ad20ddc414800f0016021c8b184e109ad021e0338f71010e481a1bbc0fd00c2459406e80c710a614ac273942322bd0ace8b381ef011a01848b284f301fa037415982a590fa214c29584e105490ace07e80671ee2021c2c389fc84ff0ae482a40fd86ee12740309165018e03f415983090cb2161c2bf827f14de42ac8b380f901e62674788806922ae402c884824f001e1e1207ec377093a01848b280dd018e45a41c59167073e457c9f08449284618fc77d85690b0e42ac03481f901fa0e948ab80f52016442477885ff054607349429672874b01a48b3916900c2459406e80c3018a02fc18c86cd074a402c02e86d322121054217915d13ee1af21d2c06122ca45a4366916709ea037404696e32a5103f6030916509ea037407c80f322ae402c884808d256e03f21cfc38b22ce01848b284f501ba12947b880f901e6455c80591090d9a139c12785ff19d50e2e030916509ea0ddc24e80dd018e030c47194030afe457c8b18493094a024c26f80351ee203e407995372212455c80590ab049e01a40f592b686ef1274030916501ba45fc8b080f901e601b4278849f22ae402c884915f011a03f43c287870f26003c0f481eb22ce0b3e87890ab033623720ebc0f922ae01848b284f1221203cc80580fd0f0a20a43ee8057059e075c8b1844309ad075e07c91570d32455424d81d68623066c85542cf80c2459427091630513112c34c847322aa18eca3a913e81fb015c12784e122c6112c07e82a2849f02940ebc2b7227d03f623981d70c76) (q (ReplayFast.packedGroup 6 0x1fc24e950327465292037c0df000641e4037877f22ce1f145c54011802205d2043c595240d004600880e501be45943378f708023070401485f90002021c85580110cde02ec02d916522c2127427881d68023012422e81c10bf2000c0008f711e06459488481eb114e1f043e1877d20f2540c282923f1e0a00448ab408788ba00a40e085f90006000408a81992622459c0408f711e06459488481ef043e1f0c3be90792a06021c28283ed274648fa040c5a500b501de83c80df261101be077800320f21dec3c3949104fd01867b8800326fd017e00084e7262e402a02dc19f2cd901660e5916480530164014916500be00a48b2856522be016c00180610b36067c7b8804329fa1dec416819108ca458421f920722c5018601491650aca457c02d800300022ba4b368f71008653f43bc877b0f4e20b40c8846522c2005421f9163240e500c57885690b0e459c2ed816b2155016e000849f094a458405d8f7080b301642b2915f0052459400185ad0b2e139457940598aca457c0149165000615a402c849d0972458421e805f09a23dc4021805b29f9017e2b284e522bd01662b2915f00524594001800100b2458405d92071ee2458c252804329fa137c21f805a80b315948af802922ca000424f843d00b2051c0cc819f262e42ac8848f712016010c16c84e700b7558c3bd40598006000457285b70396139c8058059262e40c49494029800600042b28029274a585c8b3866f2a0605642cd8ae6805316b42cb8028808f132c2a04029800617b4581916680230b4c16b82db22aa016c89f400f81ca14b40514003a212000c85581870312003c82a400380063dc40c3801100524594000810d22be2cec2b48a3509a20adc15e91612a6644fc8ab900b05b61632014c01100063dc40c384cf056e58fca9982bd227e41548059157011a03840e692f90f0a28d446e916122ce12dc03681ef10f900460018f71030e00040088029003e4ff201dc0010052007c04484bb22c213348b284f101de1274086915f21e241540e191670bfe075c8058cd3255500a6268931122ce415400090f10386527ca99913f2016038415e915725de4be48ae8785040654dc8b084b700da1112008c187001f000c7b8805300024ff2001c18700ee063c7789055022a0a248b38003001e161c9f6817f16760de406b90f1272a2a0c24c915f22c612d42df83ab22c9003e00180770512459c0c790551de20454073818722c200a4878805f001e15948af9503008610f401281570982016480581c502be20c4273916310b64592007c2030192045403b856522be540c030818107120ebc381916100860704101915d01ae035487884b722ce07bc07380670022402c0f0800f02be0fbc01d8e8522c500460e0820322ba03548b081ef01ce019c03b80470ad600ec008843d0086080c06b808f03de039c033876d090a01bc3bd808080df08ec89f8229006e10f48ae808f105a1d7c23381110c4e1374a58888d22c6455c2179332808f458402180e7008d018603b950322be12dc8b081150ad215f42c4800f201601640c9405f80ee0a2425b9161031e4154778811501ce061c0bf85690aca457ca818043008f50649e2402980ee0a2425b800322ce07bc0c790551de204540738187000207f409e900b2d9a2cec2be85692c7207f48b0811500ee00f40149163008e1594043915f126a138caba40478ad21c8c04b9161008e08fc02f85a111de0b148af950305a62ab49e24029967615f4b1c872303fa025c08a845911fe00a4023d3f7037100a60468b3b0ad2019c2b2808722be1db49e2400380ee0a248b381ef031e415477880e700ce061c37f86f90dfa000c805808d007a01bc1c483a106ba0d5c8ae856522be021c0239161096e00a403081bf21e101868b381ef01ce0714030402981aa00a4959856925624f12030d15d007a459c0338061014a00ee01d9154814b023416882d32639011e08a858702fe2cec06490f1038a057c8b184511506481c47f836b227e1a640239154810f15948af803d00ee1274a8184a50b0e481c8b293a91676458c26090f10382057a037c003201601dc144818f20aa3bc408a818714ae4fb42b49161096e0abc030c175001f10f481f8482800701dc144916703de063c82a8ef1022a039c033818700020164007820303fa43c40018a5727da4a3425b91610ad2023c8ae8059012a07040308247007210eca658001093a45fca8181432bc501868b0808f22aa3c84b648799002a004c95887e5058e120c169917f2bc6540a001c1fd21e2023c101915d01aa016404a916703de04541c4835d06ae1b4c0bd8157087607042b2801122aa0f6401d8d9b0b7e458c2289161096e000a01dc3d9011e17741ec808f036607cc9478a0480230b9c168400f80b2025437e86f905123bc40c3827500520e840fb85690b0e549c21d9161096e43c42b2808f0007540ca654001817e030c00186f92212000480580f31ee2003c0e08011030e063c13a905506ae016403740118002402c0798f7100ce00448b3910900c24594279800301fa037406193270ef251fc22290f0801f000480580f522ae03cc7b8801122ce44240f7806122ca13cc07e80dd001e1f0c3e2877d24da4554052823922ea01fc8af913f0076021a052c0030002402c0798f7101ea455c03091650022459c279910903de) (ReplayFast.packedGroup 6 0x4584009916309ee110c001801120aa00547b8803f01ce01fc3bc8833090a1c4c03680930002015c0f480e303da43c48ae811d28e619141d49169089a190401c82290eb6041c08486f32531015e009916309ee01b4049887c802b01bc00a8001171d005604e800b20164594037807700b2004c8b1804322c213dc036809300ae43c410085ef0a2a45a400a86cd04e5015e00080570022069ca0f85e92525002e0089055039a002a04ec001008e226a037c05900de17b203bc1e903d60b3a037d15f008e004c8b1804322c213dc0089055000617e4302916501de137c014852b1ee2215442c87870f8a288480592ab2a6607040cd88a72155016602191610026458c008805920a9011e02191610026458c0089055093a011c2f680598ad2160c49a80772155011e262915f0026458c00185f90c0a459401484d11ee1010e25c857f0a22124c229801111c6159a009c01120aa4424009900b039a011c0054013a212004482a80030002011c8b280ef0026035c286916700b207bc2ff821f0382070c94690f1003e06e2009c04722ca4424009915f0022415403780430ad215fc2c19161215613c424f93c500ef483cb39404380de010c7b892ab26de0fbc03b8607014101de0218f7126de4aac0378011091617a2021c04722ca44243008003008e4594009915f29fa1dfc3e2806f221203bc02185f680df4424023916501de004482a800322ce07bc2ff81cf00b3004c8af80030f861efc3be805929fa3dc403791610976481a037c7bf00b201bc001801322be1f0c3be94fd1ee24ac48b3910900224964052805f04c600ee01d90aa80df004c8af849d093e481c8b04047a21247f402340598ad2004c8af88330f4e49648b0857f014e459a00ac2bd22ad004e00890550026402c00a800b039a442200ac01320160054063806e8027004482a80030002016402e928d038201dc7b8803f0026127425f916501d601fc3bd92770b5a04d4081810521562cec878401380ba00049469401220e269400991650a0618242a040138002500402e928d0896441c312801120aa01dc7b8803f03820164063916105a6026c00184a301d601fc3bd92770f9204d4080801304d2097c89f40778002500402c80c7098e043488391090b5216bc33b868304e2011c04e837d22c9003e0e0941e80174594072801120aa0114001800b1ee2003c8b194892921003e0058f71001e45940089055008a000c00a80c722fe01da005c00f22ca0394008905500060004263810d2212066c85580bb22c213c406f916301ea005400540f5808a0d42005c00b22ca17e42ff9167091643c407a851f0a46253a07ac0690022415402288c681bf07ac27086010f9502ee0079109000204340cd90ab03d6459400890550006238c06f9167018e17fc8b184e10f95003e8b2801120aa0114001915f1e063c2c7b8878925621e8409a801120aa040c08290ab21e2066c51a8b3b05de4582005c6cb22ca03940089055008a000405d800b0ad2037c8b0800f22be043400a91090336458c85584e12ce6505c051400f89e2003a06fc01120aa0114001857f0b0e459c85587a9014d002e05d86cb22ca03940089055008a037c8b084bb240e458c27084ef01461e3c42e852f0bf245942f6800a81bf1b2c8b2801120aa011427880df22be003e273849f001d037e8b280bb002241540018001021a44240cd90ab0206037c8b184e10f19037e05d84c700ae112cad740bba2ca004482a804500063dc405d807789d201da063c4b1240d02ee8b280031ee23c0c8af86cb01ca12748bf91fd0892238c8b191cf22ce524427087890f1e1eac42e852f0bf2029caed865d0ca619e422485b70abe4a6c38040a78022415400185690b0e55648554059800616542cb91070b361a0ca8e8058802b47f400a916500df011c8844015800200540538f70802b039405d916109e2004482a8045089615a4001807f0ef220cc2418015018e42ac2c191672212004482a81cd0bfe01ba063c0031e36483478b869522cd02ee28b800122fe029e2cd810c80fb15a485584af22c223644864047a2c2140c00080471ee2133446c85430a82459c053900b00a24a4c23192aa808f004482a80e700fa1dfc3e280470382073443d900a808f140c0008047000617e4302821f03de459a03ec01100fa4152053c5f92212023427e806d0022415400181ef01c207349cd40a58ad215bc02f8b3b2155021e85581031e2d02060089055000600040b4817920160b4ca00405f8ade0c42021c01120aa000c10282012156442487881c3114d00f60e092aa805353f499b827c802305d4000802901023dc4053900b007a037c02f91650c0a44248b3804322c6021c8788117002206f2043c1c502bd010e0148043014a021a02fc0a50086000401480811ee2017c27984ef22ce500c8b140a78002004498b4043800200a40408f7122c2010c8b284f100be05d2021c17500524424302916703de00040408f7101ce12dc052916100da000c250804300fe1de43be82632156066448092b2814b1694014405f802200a42fc800300be53f499b88b2802300a42fc800300020704008900b03aa442487881e90aca457c052916501de087c3e1877d29fa02047b840a58aca457c008900b2212075487881e903b600a40e085f9000600043378f710086039c10f87c30efa))))) (q (q (q (ReplayFast.packedGroup 6 0x45e9759652821b26b441088a12b81042602385a72ca5011e0848ac515a22b1c2ef8acf15a204340238acd023a1acc565861b0d620424562854d0e42218c23a90a6821b2b3c08b8ac9021a22dc8f48109158a2b44557814f157e284c2ef8ac6826b00941eb411d959e043456888b723d204245629389158d045e34380a5008e2b3408688bf0ee22b0c56889cb0cee2b2a023c6832ca61a943a98ac9159e011c54a966900862b3c8fb80c0808f3e14023410d95a2491c56741098b2a594a063c3c7004a16642d58008812b025479f40a5818e253c052868304310296052810d15a6031c4a786a514b20fa451340a5814a2a640868ad300aa010c578934315dd02960868ad300aa010c57880c7129e0424577814f248e2b0445c94e3101e0934052410d821a042457741118d12253a086c0c7021a011c57892471186209c56090b726065a047d4410d804a1b7402140c7808e031c577810d04322bc492388c3104e22fc3b888b9101e1fe49a18a990d524d8c48088fd0dba09345608fa5025204445698399077e3c9c14b8aea82234b6c96a89bf14fd04360638aef073a031c577905325d62b02063c685018e1d4402c8a9915820154021834704323f1c24040c795a6031c57883fb004a010c48088fd0d0a0864985867d15d61b9430788cf11a21ecc9d08068818f2b4c0638a99063a00940218ac115e22a645698c3f04ae037a063cab3004a010c48180c7078e043409285a7001104363548fb3232d04262d39196820f086c1d141038e165322080c3ef015100fe383803e81fb07c486c40f98e3e068a07ac61504d903ae30d829a81cf02fc19740e5a676430a071c3f90355037e10c80ab018f1a144b88177028209c433b8683129e0c8c45c87f9017636246b28c17063a019c33b8d8281770e7497540ab843234a40558d2702820934a718cf0815734642e385a71a3d029e1f49436814b1d5452f82c3275a0fcc04ec3bf1ec1025630786b3119e2344469888111161dc4acb8f1d093e1b3a043c7150d660fec1c340818e5622e445f87e70ee201fe8eb80ab2a7101f606c84dc80ef0fbc3ac80a080df1c2439488bf110a211445c88810c1e11fc8e9862d21464fac2554069ab2e2204450887f23d21acc79f839b1efe1b944f186d080cf1acc9c340618b4a150a02fc5ab0b4a39fa02cc3e70141015e126807a80a32bcc56a8ab525a22c02026c24d2589011e0128043a0ba2aaa01fc70d0e263aca01ecc2718ea0fe461b403b83f6100a014c61b045d005610384148027579466c40118bbe37fa007c707222a1932005c3f9081d000e2d682908003442400890550006000400a81ef007e459400580ef0bfe402c014915f283e070410f87c30f56003c8b08013010d003e00a81ef007e45942ff800301de002c805802922be0004a0f81c1043e1f0c3d5805d2526003c0089055089211cc2f481bf215659cc2b486772bb5004e007803f0016402c8b0801322fe066ca9940138026458c221877d256200fc8b280ef00224154001854b007658a47b84029801e00fc005900b002a45942ff80ef0026458c27c81ef0126004482a800309be00a47b89533007a127c8b0819b057a42ac8ab806902061dac8b483090ad220da01ec0ef0a5621643e2803d043d003e00a803f22ca17fc00991630006010c8b0800f22be00a425d8f7080871274021800f22bd010e00991630886005401f91650bfe03bc27c800309be00a42958f7110ae00ec958854a801f127401f800b201600548b285ff01de07bc0018001098e01843e1800f043d00fe00a81ef0026458c0089055000600fc8af804d0086127426684b51ee24584073807f0efa0ac2021c01120aa00fc8af804d002a004c8b18003008643c408281c30b7e011c09a4043807e457c00a81ef0026458c00890550006015c2fc80672016010c07380ed1ee2455c02889910a360bc402c40438006004482a801322c600540f7803f22be015c2fc80672016010c855864900bd019e27187ca80bf17e40099163002a13e40f7809300063dc403381bb0382503a021c0570bf2004482a803f22be01340099163002a13e40f78093000600040818351008620dc0e0900b0ad215bc8b090812751015eac1805680b3076494a4057807e004418a40478e6e247a01dc0150b9e0044052856f00be00ea01fc015007e42ac02b801120aa040c023849d0026458c27c81ef0126000c41b8ef501c2039c8ab900b1ee20144af189d513220cd47b440578ad215bc02b403fad763dc4073801120aa00fc0099163002a13e40f7809300064c7a02bc4af22c1011e02380572d763dc202bc01322c6005400890550006019c01f80e700fe0a9c3bc4047802a004482a80032156015c7b8803f01ce01fc3bc87a704c6011a02bc4bf098601f42cd8390808f59cc8b08569095d010e271878c802b459c00991630126004482a80030086458403684f70886011c00a805722ca002c8bf80ef093e402c03b915f2a660af415b819b22ae44fc855804b020601648ae867322d21b3494b8ef5250e1c5c23f856d069e08c450894e680b3004c8b180930102149498d93470fd9015e04e9166802b459c02380011136000c008905522ce00547b8803f01ce01fc3bc801322c6010c8b084f700da024c02b90ab03d621f202bd16700de002c805805d012a011c02c83910086) (q (ReplayFast.packedGroup 6 0x239c4ab83bd077226bc0068293202243cca9381d524c5033e45c8177101e009447989928173033c45c880f004a02e2067c72f016d02e64bf88e7137502de05b85a71496170c51440b7922228f42e18a1880e726e404c405180e6171c0288727029e02dc0a6802307de533c08c929d08ba02bc35493f32ca61cac45c88c31102203c413862f049a02e470590831a9902e6039862500a21c9c05b814d00460fbca678119253a4d847bc822d27e61cac45c88812a2218340b280b90e0102de03980c3029e014405b8c311812310438584610e5602bc45c88b7101e200407940b78b8e01ce061814f00e6301c626870b0e5622e445b880f10021c2c6168c19126259f49809015016e0b240f4810b0fc64a3c1f2407380a21894393822d029a04040a6872700a2053c312802307de533c08c929d08ba03f49b08f790d522064067869b0d421ac4161812526ea09746f680731b2624c46994073829a03fc0a7872700e504966ef8d8b126234aa08cc5590aae00dc080803881fb02bc061814f00464fcc39588b7100222e44078d2f1bc603ce7e7965280a303cc0a780510b5a03f42e38d0d2ca62b641838e0e81fb053c028859728b622dc8f480f31bc6341c6b392bb1bd903ce0a7859700a207246f840518b2e03cc3e680510b8e03cc2cb814d029e030c3938c570d5247dc2d681351f6249fc51980731d4503ce02880c32ca6171c07980f901fa16b454f40fd829a053c39386a923ee16b409a8fb124fe28cc0398b1281f3058c05b40f3829a053c0618727181216b435491f7026a3ec493f8a331a9a01ce33d875880a3165c028860f24ae22e43fc80f300e633cc0128c87225e13149244073a4ae22dc40088b90c1e1c1c0a681c1018601cc0128a3318f101ce40783f523ba4c04b3e89e100e60b242a687bb01f901462cb805101e739846958d8b0b5a0fd4a918af280a3030c384872b117222dc407880100a2301c7e78c1880a31c9c0a7814d00ee1c2439588b723d2165c0a7867b1b2634cc73d85ad12660142061c025023200949a1927e80430cec061802f01e63bcc01040f3926e1a943aa86e7085e182c93086448043030c34581870d4a0cec36c85350a7a03cc0448021085e489c11340f386761a9433d80c30db214d407982c1288610bc4b5822681e700bc8ed869d0c460c4a061c0c30c061712061c6030d12030c0bb868b0eaa016450787230aaa049c1f8807a8187061c34486030d161a0c19d80c30cf61d5402c80f301f2159c0c3842f1e2a080c532817d058200cc51740f98d060cec05a842f06f63422079c1871259030e7cf892d0965028616082432331026604c809b019603347fb402382ea001e003812503be018c01180c30819008e09280a100461cec19884348047001c0928555053a054c09f802301e60cc407c40f3926e18c2011c59706b615942cc89370045030e1ad80070aca04942cb8555053a054c09f859900c61aa407594df02ae08b406180f90045030e2cb8565000e0d6c354812529be166c2aa829d018610ac079415782a604fc2cc8555024a001c14e859700c6124401c83612b6a008a07cc063024a155438f8a1b06c208f480940f38d5216542cc85970a7e12f40ac8022814315942ca81250b2e166c0038555053a030c0a981290b32018c09a80a10eb21a0c11680f32d1635bc33d85852bb2183c45c88812a2209ec47694ef1b3103ce8cd8f8f094a1b848d040c3811203cc0f040078b32001a011c30d0d1d001e061802303aa049435480a10b2a1d64003842d25e1001e011813f012e0544067812501421aa406181d50b36018cb1c85970aaa1d640ab936d0d4238cc4e1832b0a52001c0db823f01f1055e09280a101861d6403192e91e71030e19a8023027e064c35681d502a2166c2cb8063024a055c18180a10ea61d34341813502fe238404b803908a208b440580c32b0659b425e417f80461ab40928151027e025c05080cf0dae1a6a011c02302fe00d40c881938eaa0cdc4cd41918aaa159c0bf844908d600d42cb85990b2a018c347859b2c7206dc6aa418b96ba3b420bfc5970aaa159c2cc85950b36018c08084730d0609c429f86af2c7204940a0813b06fa1234054c2450421008e2cc85550ace16542cb812501421d6434180a90046112c0bdc6d7072d02a62aa85670b2e02a42394157a61e0c0a01bc0370d52188c0ab4179813203d20abc2cd01e902e6012836080c7018c2ca8025017204a41a185991cfe1cbc45c87f906d249fa05cc0b9015205d207ac69d0a1e1a82054c125015102e6031835f06ba1aa4092855501ea0c0401c80b9089205d42f4835f090e5144405413baa66089404440f580c60d741af85950dfa03d488986a9024a15542b381e310320bac35040f580c60d7c1ae8555012e00e407a820128a211242b340f59d76018e0ab85970276545c2aa856700c603d20abc5970276545c310861502ae11cc05c41578276545c2aa81570acd03a607492152ab5055e09286a90b32165c02e8157060504eea8b86210c46009439181790276165c2cc8157866a10da09dc1250aaa58cc09d819302a2055a0bcc13f02eb165488941578d5258cc26088ff1c82055a08bc11724fd05ae8c3919d083244820b4c0c52625057e97992331801056630d865923fa1a6a0a1c72100e904f615a819c823b425c7ab818b208d) (ReplayFast.packedGroup 6 0x2ac0858025043206d44b8417b92e2011410c867b015600940bd81b597e63114519803a82f7051c01283ef05fe04642b386a523ee0794080910702f5027e10c809f0b5202920cbc3f9032d02ae39788b9004a086406189ad013e16a4021404592e2009405581d7008a1a0c4a740458e5e22fc3b888b90fce01140a0824d00fe06d20ebc0ab0712189406f8971004a0f245f941b582ee325a055c683004a25c44a781d7015607640a0824d0e161cb420b88b911861fe441390bb036a506a0edc6e5032107664b8802501560504126827120de2fca055c6250155075e4b880250c4a02ac0eb88b90ff207640a0824d217624ba0ecc6250156050412690bb192e329c236900c83af25c4012862523ca02aa0eac2770281074e49888f52641073e076819e83931bc48378f28838b1a9c23841c38d4e4ef20dfc72f11721fe402b92ea837b053c8a94083810609aa0ddc02519bd06367d790e5031a44e2055c0ab18ed06e61b692eb16fe04bc56541999cca170c74c41919f5a284c28083fb068a209c3ff87750836107485d921f01da07bc0cc40f18b4e403c751402187aa0082033c70d0d66183c43b888528c6556c326400f8d66183c1c4872f001e3e3403390ed081e22fcaad88850ee21f5478e938309e203c40c840a3851a3292022c027028100ee60b80251b0e08646c493431909009e12681b90fd2228c03f95d11f0a1b2c169802705860b74170831f0146145c01d88d5037609e201dc177049a06e4468900906ea1cac45c87f906ce0db4377834903a6011401d40a382ee574412681b911461b2c36786b10cee261c051868711aa136c0dd82950a85028e0dc88a320120dd439588b90ff24bac6b893831aed00ee0bb900906ea1cac45f888507121b3427480a30f121e143ea82850c9a19dc70d89e922de06943094027849a06e43f488a300fe05dcae88f8507121ccc9dc86b10da21b3c18f85170376235480483750e5622e43fc836706da0d2401d82e109d2074c02280a30f121f54142863b004d00ee12681b90fd2228c03f8f8527721ccc35886cf0a2e06ec01d40278d0e037c2b882b7053e009a0ddc38908a2112c34382b5056e12f406f403b82ee09dc13286152ba209340dc88d10712235480483750e5622e445f87f9110a4bac1b386ef06920b2c3f087e30faa205c937864d037645bc01d86128377391470d41b9867e47820dbccb507fe3212006c00d076d06ce006882a835b00349cd41ab801a464a0aec00d02b905be006816e834b00340d641a3801a4ae2087c00d021d067e0069286833b0034909419b801a547a0ccc00d1e91064e006957a83230034789417f801a1d9a0bec00d0ebd05d6006879682cb00343c94157801a21f2098c00d256500660068018825b00343b14127801a2322092c00d25ad046e78a81a51619027e092811b0ea6009404f8385213e36241258baa813f1a94a26811b024a095c33d802f024e1d4c03d800d0e0a03fc04f8961188a0edc61541258cf60c8c45b91e9005e009464b8595072232ac65a8d211909046e36e80250f5a049433d811a824f19ec12680250d4a513408d86dd024b009465a8bf307de57bc5a48c9705ee17c208dcf851229042e03185b68023004470a40fd8baa177c69d40f3985e55ac62e40d1804a49fa05cd0bb1b3902de5e685cb1cdd024e2d2805080df01bc72485a5016d01be0378ecd0b5e02e2037c06f1d96024c33d8ec6812701bc765872f117222043418ec31fa239da037c0b901260e240128cdd01a219dc761806f08c239da068cec701a22f5405c85a92bbd03460128cdd0e5e230c41388bf0ee2034470380b9030e29340e080f318ca0f247618a331b6103ce00680f28127009466e872701723524049906f073a3b0a079c31d289e477c2cf852701de14748fc40d18172009466e872f11721fe4079824d02823b0c12b8c6501a249c2079c02501fa337205cc0b701723b3401285a30e5a22e43fc8cdd01e63b0c0a0824d01fb4bac6d840f3801a009466e8b0f01e604ac09880b91d9a168c39688b91102293473b86dd1fa211845c882531d8e1d8c33d88951d96148403889b709fe1afa079c0b91d9a00942d1872d1172220466e905724a2093437781411d86544473b40cf8a7e432a05cc5a7016f49a475e40939d9a16a4028406f801a12740c38a4d1a9216bc7668f8518ca018c74f92a500de479c76388b9117e22043b886a9293a18a45c8825304b619ec1e282970dde3b2c0a1800124a21ac414586cf00e21f4c3eb85250ebe04b443040918afa557a01cc0250071023e3888f2c80d30034034408d8d3a25aca36400d816e0034045c8b90e5d0036045880f001a023c048802512f6265c4cf408b901e239c4e085c31389003605b872f0172003404580b7029e0234af78a550b8e2872046c0b70792022e045895b1172203c0488975245e257a045c08d004a022a046c8b90fce024404682e1049a203c47380b7029e05044e9408b816e053c45c87e7011a02444c992fd028202da006c0b70172033c006802f0185003645c80b9019e203c07988b9101e003447395ef2ca5003645c8881019e0034af788de8073018c058400d8116023c049808d077a0ee41ab89af001a099c12694630c56251c30687210e0200e487c901d03aa332201cc7210236115c01c40f38c4a023c046809112be))) (q (ReplayFast.packedGroup 6 0x4bac6d4407f849a01bc0128cb9004e33540278705293a118401d85a524fd009e012801b009e0f2403f8e03193a30bc043824d004e41bc685407f809e0504027807f0e5e22e43fc802519b209349758dac80ff021c126804f00fe01bc3828081009e0f24a718c1c810f0504027407f879200945fb872f117222fc3f38771073a01fa03ec6150d4e03d434194a300fa09e200dc0870036027c75a801b010e02e40178d4281730294043801b1b52009466a804f00de1c141f483ff06de50fa04fc08700364b8a014d2471172203ca728029245d006e02780a507d2053c1df801b0eae423c462839302a9006e02780c30036566c62e401b804a49fc04f804f0e5e22e444080b9049a098413795b70252006a05cd6530662029404f804f029e1cbc45c880f010e0fa41a3938505860f6c1f9808e813f537c052408f878200e2043c0a5010e11b4068408782ee01bc027924711721fe41ce80b880bf1184053404f9cfe027c02f8d471b5e01bc1ff80a5017a001c74e83ef004a336c1a3804f06de200a02fc06f017a017c01d80a5000e0304435808701a6071a043c0a5000e3a741f78e7f010e3b04199808e81a736bc05e80a5000e017c06091e91d3a1c3c73f8721052e1aa401780751a7e3812060c03b1cea021c760887f113e3f440e3867b052e3b2429086cf0d621aa40a140bd817a029c73f40bd9cea021c7608461004a336c6318257112e36ba043c0251b5e19dc0e386831d92336c04380a507de39fcaf78e05030a01ba043cdaf00de029473f846d1c0a318c3418ec91cea02f4290803b0cea071c359870d010d02f663186831d92029473f846d1c0a0c740378daf051e477a05bc521007502ae46188271172203cb1693032d025822052c0ab014a02dc2d48a84816f172c05280ab0b522bd2052c0ab014a029e2d2803a814b02dc12a80a5064e04bc05585f90bb2015c82b40a5814a02dc5e98025169a19dc0608bcc814b02dc05e8bbd17a62f3c052838908fe02ac2fc85d90e5a22e43fc8881004a2d340538bcd0c1e54449928235050a217c3e940a7814a00945a6868317a205041388027167102960128b4d014e029205ec595015502de2d380aba6a6144a014c6b10051029e1d98b62814b053405b409f8b522c32047c7ad1d9101a6012814d00f609348378b5080cf1c147d294e30ede012c16a932080c703ec28494f6809f1c3c1ff88b0807705c401d4045804a036a01dc03b0cfa034c04f804f014a018c022803b004a2fcc34480bd129e08648128c9705ee019a027c0ab017a00ec10c86890c1e0ffc031870d129e1acc5bc89d705da058404788cf00d60a0c4f080690882044c0278110814b018c01d80a70156037c34082190b5e02941dd860f07fe0d1438690230466058c40189950ff2203c4f085e321764b942a88253061d037e05380ab07fe253c5bc88d1100a00ec2cc8391204616bc05240ab80c600ec78689dd128a00ec3a780fe814f02ac031803b0216037c61580a70b4e2f72053c045014e00ea06fc0630216305c1fc806701bd042e08580ff140d042e01d874f13f200ec3a8874f0e7a25140c2894080cf183c35994ab20e6163c0b088cf11a2234c07680670c02220444587db2b2e3c7442e84e52a11018e0bd810b129e018c01d80df1f8e095c1a1834719e21c741e3812282f70094af5415b8b4e49fa043c31d274d018e03180bd0432183c012870d0076021c4a786b32b0e26040db8c850b3252ac4eb8161069a023c1c888cf04b2094445781130a9e2204acb811189ca06ca043c025007616bc05280212b0e325a031c03b010e0442022c171004a24bc02286a70431011601d81110d52056c62380451bba00ec086806282b701140ad8dcd02f61a944a7417b82b61aa40bd8c3a830b0fe410e95f482f706840ad86b3007619f4715415b807604440bd85c70d5200ec33e818502b61acc0d0415b82b600ea0c2ca75007505ee2e380450076169c6e940458d52015402295ea82e3169c01d4045807619f40b880bd04321cfc022810b129e00ec1ea80550e7605ec694838f127905ee05e821900760d147e38f0c82e338ac2e3815b8b4e392a085c689007502f6342803a8157044401d40638b4e393a022c03b0d4e00bc4c685af018d00ee4b880450432018c012803b018624bc36e824d01561d6403d80ff076902aea76815b077e08644a780250e5e22e449786dd049a094c061880f0ff20e24007807b128a034c0e092f3052e000405e828b275a50bc3e98401020a1edc0d883e5255100ee4b8804502b600bc01295eb0076027e71885c300dd00ee4b8804504321cbc45c8f85013e203c3fc80ab007630ac0bd8fa90016065c30d82c30d620e02055c0ab1b9a170c6e840ab87de1cbc45c880f0ff2065c4a5409f92e20114031815b004a253c10c809f01562eac5a48b8716e6003c7d4800b02e22e92055c0250b96329c0608218813f25c4022872f11860864012803b013e172c0558bf3188e0dfc61540ab9f0a329a04fcb331f0a2d22031c04512e2056c02289710156042c0da81d712e21cbc45b91e9004a027c2c88bdd00c60e440c28b73174225dc5c341858b92594c0c28dd2813f027c4b841d782162e7a0dac75500b225c402280ab005e042c5ee417b804a08644b8896117e6311c622803b18561c14006410b82f625c4022867b013e) (q (ReplayFast.packedGroup 6 0x1bc03481c1004a01342d4809d00fe32340218307004d01fe2fc91e5206a274403f409d97f230845508345060e4efc2e992d880ff0d141fd88b9116e230c3fc91e91002209c0c88fad1426040caea841d0d6e4bd40fc831b035901be012804d1aae302c63f903519f50136026806916cd013601283ef005222e43fc880f009a31fc6ab819719f501360038bdb07de009439588b9116e47a4037807f013a0134673409da48202562ef800c80ff332c1b78d9e80df00846b740679e0e41bc02583450e160e544138feb2bda0fec46594d50322575490f850103de190c14180ed0262043c8974021829e00345d18021009e053c9238067001a22dc91685950b86398c8c68af880cf053c687404f829e48da014d2472d1100860148a71004100a6af781bd2bde053c76995ef029e1c140148a43001a1cb445b922d0036352c588918d000e3a82014d5ef029e062c01d95ef029e013c6988e791e121aa43598e83005240b2027d247117e1dc44e585c71a963b3c35480292ca501361b78dbe804300840a7807b049a41bc5b340278b2a332a010c055029e43d200dc5c1001b006c0068599014a0fa4026807f030e013c00680272676019c02a803b00de350474a8163012a14840108eb8812b01fc013800d009e01541ea8021019d01be03780270bda01fc033804f00aa00ec006851f012a02742eb83d5004214fc8de409d801a1a1474b409580ce013c01d851f00de01fc006805508c2025433e802101e20e6c74d409580ce013c01d800d00de009c2f6804d0bae0e3404a867d1a89025605283e9009a01fc0c3800d26764cc203fc00d0b5e01fa033c00d0b4e019a043c4bd0075019e00685990b5e01346968d8d1cda2bd472f87d900dd0136006867d009a009c738404d801a006c1e186890d0a0094052804d1d7e291c66c8dad00ce0bec84780c680cf0e9c630404d801a166400d800d0d0a1d440278025007601bc0268cc71b363a5c1a380951f8e0fcc04e8c54809b01bc0068685009e00ec911804d0b4e052c4f2404d801a006c342802514823ad42d980b08037006c0438def001a1a24701804d1c02013c01d85a71bfa488c037404d8cfa003200dc0250036056c006401b803616bc006401b809a01fc03380b9043601bc12b87fb017a006c6d640bd8172013408680668173019c013804d04ae01bc00d8eb9063a30fcb29404d817202940038027014a02e41f794cf009a003406380bd276a02f403f821b00de175c7ff95c6817b009c026806f00fe105c0068eb51d2a28ec05e8d4102da0d140b194e10b5626644ca8803100e1dd4402803b04a6096c2f085e30ff2211446b882324663eb420e841b025605bc0a5818f033a04b423b84a8817b003401380a501720fbca67804d018d02e6013806f082e3174079808718aa0e8c60e40878b32003203fcaf5001a171c2d38b0a80cf009c0269236809f16ac006404d8d0a0032013c5a70019006e344800d80de009c027800d0d0601fa006c027009e006c02686a50e0a02940288463211a019c6178967183a2fdc006867b18bd019e03380a5004e013c00d804d0d4a0144846808718f60d3464e86cb0cf6335c92b80ab21d9021e7c2804e80cf013c0268027014a0144352908d19ee436c644404d80ce0134013801b009e02943528087185e4d0c061908d1939021e01386a5009e0294033867b009a1c1400d808712ce307462f90b7001a2fdc0a2908d01e5021e01386a5009e0294033867b0e5e230c41388b723d222fc44288b9101e0e2438286cb03824d0c061908d0b52322466b8043216e4c0c00595990d6e43b410b92c703de021a033c0b900cd01fe03f872e81731a0c013407f91721fe401386cb003637fc0128da919aa4bac1a380aa809b013c39788b723d2009c00d80a507de01fc003804d1bfe3a5c3d68eb512ee36a2026c027014a0fbc3d680b9014a001c027872f1172220405e804f004e029433d87051cda594c75b8a3b001a3f44876927f009a00ea05ec72f116e47a42e38d8d12ee397a05cc027014a0fbc00d87ad249d021e1fc960907be1bbc1aa835303621ef4947886f024a05d435c806d0c9d01fe1e4804e80eb0c84366815702ca1e1442692f909b213aa013c025004e336400d8e03009e1cbc45c8dad0ff20d1c1b380ab00dd009e00d804f014a009c0379247117222dc4078801010e3e1403a8c2f00fe342c05c8f87119653049568007275a57f205cc01b2656342a03fc0a50036013c01380871f0a01d461783ef00de491c45f87711172203c03f800f1ad638047d28081861604a416189bf285d01d60278027010e3e14037808104a601d44b38c1d013f491c4618827116e47a445c880f25aa3ea485b95992606002c0fa80ed0a023c8a03ac027009e01bc0439247117e1dc445c880f0ff202941f786a9032e027c0078d8d1b560a5c39080070cfe00ec1928074813f013c03792471172203c3fc8087014a0fbc0cb88c3116e47a40ed8cf6810f013c03792471186209c45c880f00fe009400d80a5193a021c1f786a9013e31ec8418c88813f009c03780870d52009400d8c9d009e003c6448cd707f2186c14b872102b247b2043c01b004a327402792471186209c5fb831d26063222013c06f004e019e0128cd5003637fc0278da907f2019c7d4407f849a01fc040c04f004e1b7439788b90ff2) (ReplayFast.packedGroup 6 0x17c0128cc480bf002c92388c3104e017c03880d1004a004c2318b4b0b523f540214071a48e0d1c05594e280bf491c45c800b1b2a594c223846307d601ec5ba8c87049a16a4adb812f021100667338f8b1cf9002e005814f004a00bc0e8400b8032030c0458f850015014696a808d2b31006600c964d003230b40458019004a2fc460a80510e5e22e445f8845110230d4519859500be169461983750c5200ec03a807080a300643128051180617e403f4019811601f4005872f1186209c45f87710116024c63980190642107c07786d48033022c39788b9101e230c413809318520d1c052807d0ff24bcc04f888101461b7412d825312e631cc09688bf0ee2067c05380190d9e14646294019829a1cbc45c87f918524bcc04f89730dba096c1298881014600643f2817f251e203c0e0850109fe51d4a1781b10b76218c2ca8c5a814f1b440d186d4814b0fdc20e81e907b9028e5c880a6813f04ac2d48aa68127022c04986dd04a6096c39788c3104e22dc8f488b9101e1fe4440807d0bf205340e08705013a30944ae800f1846027c3b7841f270e263c1fe86b501de029204fc727011601f40a680930e5e22e43fc880f116e47a446188270dba02741298c2512ba003c61182970e0a096c44083890642028c92a874507fa1ad409381650cfe000401d83c51722011c0cf809f2399028e045807d0bf20534049872f11721fe440788b723d2230c41386dd013a3094190825312ba003c611870504b622040e080a3081e107435a81ef014b05940d6867f013e00ec1b48b910696067a051c08b0e4e01f42fc814d01261cbc45c87f9101e22dc8f488c3104e1b7404e8c250642003c611829712ba1c14129825b117e1dc4440838907fa1d0c36781a509e6214c093816500020f14023809f06d21bbc1a5862902fa13945c8852a813f2574129825b06ca04ac0be85950c22353c60d409d83820fe47d28fa9145a566498181051e1e1ef43f294748127024c03e808b001630e436e82530e5650d43b788b9116e230c07687f9101e47a40af8365013e232c20781ef0a020274600895920c102760ed809d1849027e04580930e5622dc40088b9101e01f40058c290272304a049c7050e16304a03ec72f11721fe40128c672ca625e493f896900fa045a045c14d013e030c60f809f01860294397808b0126034204fc5a500761a94846872f0116220404f89ad0146024c60c8fd10cf6308a049c7f90d960d1c97580ab146619ec637401181260042051c0a31f0a305433d8a3318650296061964c8147009404fc5a90cf6010c052809f1932028c64f40a5998a33a4051c05f015d027e04f85a50076118439780af20f622e445b8c8f0d4a203c8f480e2813f1b2c5fa8985190e32fc1fc925721da02bc85b809f1196103c12c82510416085c29b8501007602ac0b2845f06aa05f2005c14d004a1cbc45f87710026002c5ff85a50145002e052872f1172004c45f8771108a22040e08705001e169401d80b10016326464f807100be0c5a03ac5210609002e39788b911022e444618827116e47a442883f92b324c0c00590b7283614040f7895517ea170c02f80750c5d02c65f78c832476321a02bc0250e5e22e43fc8057022d029631285a50021027eae588ca813b3d141fd881111a240dc92a808d8b72003203fc3890022024c1c480110b4a382203ec253013d01be09483ca80d3195432f870080cf00dc6ef404d84ae3bda013cccf025e2f1a010c0250042009c12681c88043009c00895d10042051cb2a804d2152000a026c0110c76009a010c011004e18ec010402b88d601f2010c02100220134236853f0c2a009c0128727007608dc15a802a809b004430a802700420094393803b026a013429f863b046e00ae09f82b7097a00ac2bd823d06c1013600880270c76004401382650022574401390e3002216540158727026a013435386152ba2009c1268021004a00ec89b8567207204a409f82b705be19dc14f88d50e3212f43978517117222fc0a487f90ee202341b686b10d9e004a026c3c9002100ae0159392804f050400840218d060046012801100a216a40088027248e230c41388b723d222e401080510bf205340e08037009a019c4b683fb1f5a14040348bf5130a543420d8fbb033621842ca833c80d30fec92388b7100222e43fc89ad289648cc54d81892141019e63c89ad180d013601b8011004e491c45b880123d222e440787f9118600840a6800707de013463c819719e50136026944b246644c4033404d808632dc07c8c86806f170c006402780420034013872f116e20042e18d171a71009e008859500a1008600680110042013401b814d02a6009a01bc011029a01340a38727004204d402886a908c6026408c8151027e03ac0a38007006e0fbc0a983610e021c942b2851b0d5200ec0ac84bd056e04ea026c01100a216a4012802100220034028859528ae053439381350e5222e440780270d520fbc2318099267604642b382ad03be3c540d38ab1008e4b84571402780a21654a2b872911721fe42e18d071932430461640118042009c51f8021004e35bc00885951be5004670a8011119500a689b82c4804f0094037802719ce00a48378f071172230c025880f104e074c6df402780de00941fd802724fe0d140148feb1e0e536c45b88c3031247a44008066804f)))) (q (q (ReplayFast.packedGroup 6 0x13403e87fd21664bcc011407d90ee1dc4a31951901490136026805080bb0044a8c8012804f1d5c04194df077e088440a85eb0089005600980b700f9003e09487570b4e003c047810f2c5e0fa40ef80151e9e578c2b385490dbe07fc0904015801e04a408785a70b4a00541f481df2c5e023c4b78567077e039ca00400f8252169c00785a5014600562d385952c5e0fa42d4953303be2cec058400f8b4a16543ab83d3002a182c1df8bd70eae005430585a702520f4c05785a5004a165401385670dee1bfc0068d2500ba003c15f80a880bb159c37f85950eae182c37b8d25001a1bec28b85a72c5e02e407b85430a120aec1548e530ce20fcc053816100b3170c0234027802a1d5c09485a70c160164af1805c801f009c2ef800e815306340548f3b03123d7a054c12901e6063c08e401587a6165400a83bf1f7100563ab812907a6169c05786050b4a165400a85670dee1bfc10a82bf0152031408e80ef01f23d62062c18f03123cd407c8f3680bb58bc05140158252043cb17805d2bde1d5c8fa82f32526394c06283bf0029043e2d380a2801f0044097800e821b432c0c49124821746f42df90fa821324cc6e24105abc21e8c2a3403b894e00ea081c4770075040623d803a81f711f401d40f9893e00ea07ac51d007503ce250803a81e3128c01d40ef894a00ea076c45f007503ae292803a81c711fc01d40d381ae034a06fd5ef0481018e267806281b718540e140d98a0a4fd2069c0cd0425034626884b2819f0fe402f40c3852e19fc0a140b5806602d40c080b08183009400840bd805601f41d3807e8177118401d40b3868e0d1400c409d813a111a047c3e7088e0d6c0474017802e0482001c0030165009e00180268173000c0ca40b18006046a057c003161902ae00192a0807b000c01e40a78006071a052c00318e1028e0018254813f000c0b3409d80064daa04cc0032d15024e0018e7e811f000c8ca408d80063aba045c0031b4502060018cce80ff000c628407d8006330a03dc0031cd101de0018dea80eb000c747407380062892038c0031945017e0018c9280af000c6404051800631d2027c0031ddd011e0018e928087000c6e5403980063aca015c0031b2d008e0018c268043000c6e3401980063402008c00319dd003e0018bec800f2ff4001c077009e000c03d8007049a1cbc45c87f9004a16542d285a90cee00ec00c800f0176008c0dc836d06ce04bc3778b7706822e12007c72f116e47a40018047004a00e4009400780ae000e3978003000e165402840078006001c008802100760504ae890090c2a1a0c140827911aa04f40e2859508a211a2001c0110076017c001804f0792050430a86a70cee00ac9c9813d038a1c62001c00307de01c4039800f006e3a22007c0110cf600ec1f7872f116e48b403e804300ea011c01280031c22003c6724043808e00940018ccb0086316203ec0110cf600ec001872f116e48b46cf8db900eb3b540064073802201f403a800c80e3017c2d483ef0e7e004401d81410c2a1a0c33b81d504ca10149c980c501b2150c0448e4d027a12f202fc0110e5e1c9c02f873f07de01440a095d10c2a1a0c33b81d504ca10142c580d91c9a4a7202fc05f008e1c9c34186a726ed014645b91e91172203c0018ed300e240b4028807280fb1cbc45f87710076011c0018ee51d1231ac91d8e1480ef1a0c0274075800600942e18cbd008e379439788b723d222e440780511b2101ce0238003147d01c600181ba8023011c39788b723d222e44078687000600942d2902d0022382493f80511da500460238010809f0034023872f116e47a445c880f000600942e18de51b2232f40288e88808f011c027805f800648da027c0470e5e22e43fc80250282093408b4047805e00842d280210d0e013a007c72f11721fe44618827116e47a4407800e8087000c6f990351b3d00e601c90410b962d5c5a395f5168900e665f8cc5190e57d464c40238e5e22e43fc92eb04110066393804725d6010a008c0030b8e3b4c81689791bc9003e04e92ea8017155c37d86a902f20462001c0370022002c00786a900e604640a78625066200e41df89f30b5a000c4838f791015004603d824d0dba0094007800b2bde453a007c14d0c4a004400580190d52017c1ab86fd0dfe1cbc45b91e911721fe41f78625004600340388ddf1bda32646b39389001e4bcc3588de702521a6c33f8567220e0792038c0190d96002c354809900be0404369843b001a03fc39387590b520d5c1a1872f1186209c45b91e9117e1dc445c880f0ff20fbc011807100ea01dc6c58c8702124e242ef854d0dba096c12992250d6a057409b40779a42065c65b407580160fbc00c8cc51b321b74979824d010101c6006872f116e47a445c91ef00e2183c00788af0a9a39aa038ce8d1b263484732405f8e5e22dc8f4800b00460064365805f001e1aa404c8119001a04040388d931cca34846f34071a8ee0d8a02fc00b00321b2c39380770e5e22e400583ef0c4a009466286dd049a017c3fc81191b324bcc51981291d1a159ca3b81012651017e05f80cb06021e5417c401980be002c03883ef00321ab41ad944d249d00660058071000e017c3128a231bd23a440a795ef00320fcc198808e80e3009451b81bf0de1017e038805f1b3101c602f80711d2219ec5198e8c80e3) (q (ReplayFast.packedGroup 6 0x41b400382ab00c6001402b8011009d0056007802f001600ac0118021035e54cc00382ab057a0adc0008eff007201040218015222e447c7fd91010d2e01e43489128808700ac0119533218a3f8c85e90a50d2e01e434890ce802b003c278802f0056008c0d795330312010c8c2901920ce451403c805b0d220052021c1eb005e00ac01181af0aca1a5c82f904f000a1a449308a0d0355010686391a7224215940c49068807301ac07c90c72242406c8c3914703d6139c02482db254603d490540218056008c017801b00163c542b296850042003c04380ef28e21264a548f991f364b2c3a180428043001c017800b01b200ac0118f150aca006c01481e702d200440209645009a3f0c3a180208037008c02a801b001600a492d805f043600e42b480e300b2001c92d8d6101d6003c06c9120807300a40118007005e00e201bd25b0a7e00dc0074039a4b600e4758405f8052014e003805280b3058c849405580aa002c0158b2280ab006c00580291aba0154017819880ab042492d403981d600e200dc029003500e629f800e8037006c01c40538056008c29f81cb001d0016a998005056e0af4155904f20be05cc0004051a33603e48ce404d809a3e3a027ca0d0001004600881048097004411140478022199a001c7310005011638e8002807f0044033403d8022384201dc739000500e60088e0e804f1cd4001400f800616bc001802f0b4e0034013800f00c1009e892802300723e5c0c3818f1c5241ac2b28115010e4c442c392071676009a01cc0030b56000c0c38039021a41ac0298925231254cc80f966d01ba00bc86585652356012433e82ab056e06bc0009149236608ac1438fbf087a03ec0c982848073000c2cc8003030e169c2d5813315ae1a14063403781d6396a015c5af000500a62d3800280471a34001402180ca08347cc40198bbe17545df4011801a000c2d3801105c5005e34280028023000c3a8873907d216ac2d79071002254cc06882bd011259b400b85490fa100568d791bf01f246da008c0030d1216ac2d3853f0006005401785ab00221ce433e873100aa021c78f8496802b000c2d7802f29be0112008c00307d250dc001867d005e1cc439c83e90aca53a42af85ab0b5e1d4483880450d2e00544d38010802b000c01785af07d21594a7480450c6e1cc42af85ab00aa00a41378f6c8023000c3a880a0801f003c5848b18801f177c2ea8b04801719f400140078d12000e0128093000e028c07f8003001e01dc30385a9015e0fbc2d280ab0d0600bc008800b0aca029caed800d055a17a459d801300ce02340c2808a8027038c2ef818c8023000c4938007801e001c038400b8cee000a003c00d00b2170c03f85c30056170c001802f00f61a0c01040038126169404980070006027400586ad001e02641c483f30d96027c036802f066a19ec1c18499002202bc1e2816a80230b4c107912122360ad415482bf2206443c0748f588007003c00580990712004404f8039004a001c365806d000600f412b867b014e020401f80bd135a222405d88650ffe225c1b383cd0dd5002e03b802f011e01b4387800d0bbe109c2b94007804a002c00380190046000c02380510176225a003c09f000e004400a95910025008e005809f005e006401b807b00fe008603a831d00f9006604f8003004600ac01080bb016e4d3a005c09f00da000c01780ab014616a4057804f001600ac01080bb016e0e6c01d80a7107e212442386a923d2064445480950031002e1f780ab013e000c01783f9006e01ec03980750e1e01f40c280a700be1174076804b1e861ac4a6b800b058601bc2b3404b87f203d4366804b0e8d017e04f83f900da017c42088cf00761b343a3404f87de01b4001802f008e020c02780bb016e00ec4208847110222a4acb86cf014e1ac4390829706e5027e0078070812b1b3c35880c2807300bc01c83f9011500fe0368003005e029c01f879e81030204001406d80da024a041c00f005e0264206809f026a0392036c5a900da01de02c800c80db02bc007806d00e300dc03b406d801a020c0388003005e170c2d2807b07f201b2047c03700f5020e01b802a8103518c053406d80fa1c3c03681010206012c04a874880fb02547ef404b919e235c3fc880f104e4bac9798a2d2c5a094c025812b03d2073a038c02501550146028800304ae0302008c00f004a0044067807080cb41b40328a4480c317b48de405f87de0dba007c00f0125009e013800c80bb077407891b521ee16fc8d840578332177c82c404da33603cc8ce40439f1e010c07780f101ae466c9f0919c808744747c78f63031e0bf4832402f8b3216540494027821646e2007c5a9021e00bc007802704420efc729967524c24b2c030402f801e59d41f493a2801f169c01280270b9e01341df80a3001e394c1f9926101be069c017801100ae4bec02f402f805e27b43fb804322e20062026c0270b4e0884051402f81660da2013c5a7005e0aec19683390146037c2278201004e1052017c595057600bc19c833b0eae1694305854320b6140c06680d3008a0d6439f9414805f01342d3832d06720cc419d802508da1a1c01786a701b606a421586970b2a02d4b20404d8b4e029c19d8319004a000c3078595009a0044009805d0102228c4458f1d0b4a038a026c33106760c6401285a7001e) (ReplayFast.packedGroup 3 0x60c06b8493004e295ca39801505820b4c17a82e90003012c7f98001202e45dc832911d01c2021200cc01107de011c00ac025002e0f3c1604003800a295ca3981df000a060c011905b000a060408f809100061c04007861b000a060401a818301ae008c249801514a6009c52b9473009601448268740802b00140c08183003e02b2008c02f000a008c77e40058052014c011802f003600a400a800d0bda001489385df01fa00fc1fd800700224472002c02f0056008c01080150cde006c01484c3001a17b4a9980051fc640bc86681cd0032001c0f38424800b00bc014802b00420054337800d0bda002c01181af0312))) (q (ReplayFast.packedGroup 2 0x17b40068009003a00b401880bf0192032c0668133146254c4a8d801280070664767803d1dc22c6c0838db88003001c017802b000a02440c1818101aa00cc08f800100d20a62000c0050306035c0c0803514a6295ca3980110006006401184930016005402382f105ca0b4c0004015801600140c0803514a6) (q (ReplayFast.packedGroup 1 0x11401283710bda00240068097003a00b4018809b026654c402e4003802e008c00189130002009400440038006001c01b400380060004022802506e2) (ReplayFast.packedGroup 0 0xec014800b005e00ac01180070a7e003c00186250002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39464 : (runProg 6 (evenMask 217) (s39464,get4 s39464 0) p39464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39464 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z6939 u80 80),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4479,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1569,(R Z5208 u93 93),Z1569,Z1569⟩,⟨(R u46 Z2469 46),(R Z5627 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z164 u20 20),Z3776,Z7164,(R Z164 u20 20)⟩,⟨Z917,(R Z4740 u102 102),Z917,Z917⟩,⟨Z1779,Z5325,Z1779,Z1779⟩,⟨(R u116 Z2703 116),(R (R Z5737 u102 102) u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z387,Z4003,(R (R Z7401 u28 28) u80 80),Z387⟩,⟨Z1127,(R (R Z4858 u102 102) u127 127),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6723,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z543,Z4265,Z7657,Z543⟩,⟨(R Z1337 u122 122),(R Z4976 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2221 108),(R Z5526 u93 93),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3357,(R Z6829 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3615,(R Z6998 u28 28),(R u65 Z22 65)⟩,⟨Z781,(R Z4542 u102 102),Z781,Z781⟩,⟨Z1633,(R Z5229 u93 93),Z1633,Z1633⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5652 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z268,Z3827,Z7203,Z268⟩,⟨(R u84 Z1001 84),Z4778,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,Z5349,Z1822,Z1822⟩,⟨(R (R u117 Z2770 117) u125 125),Z5796,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4060,(R (R Z7446 u28 28) u80 80),(R u65 Z428 65)⟩,⟨Z1202,Z4896,Z1202,Z1202⟩,⟨Z2042,Z5448,Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z6745,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z588 108),Z4320,(R Z7736 u28 28),(R u108 Z588 108)⟩,⟨Z1379,Z4995,Z1379,Z1379⟩,⟨(R u108 Z2276 108),(R Z5556 u93 93),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3415,Z6851,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R Z7069 u80 80),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4628 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1668 1),Z5251,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2625,(R Z5680 u109 109),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z319 71),Z3863,Z7243,(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),(R Z4814 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1856 116),(R Z5370 u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u117 Z2852 117),(R Z5826 u109 109),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4098,Z7494,(R u106 Z476 106)⟩,⟨Z1232,Z4935,Z1232,Z1232⟩,⟨(R Z2078 u102 102),(R Z5481 u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6769 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z652,(R (R Z4379 u93 93) u102 102),(R Z7767 u28 28),Z652⟩,⟨Z1426,Z5023,Z1426,Z1426⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5578 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7120,(R u65 Z70 65)⟩,⟨(R u84 Z891 84),Z4667,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,(R Z5289 u109 109),Z1724,Z1724⟩,⟨(R u116 Z2649 116),(R Z5718 u102 102),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3927,Z7271,(R u7 Z336 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4836,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,Z5400,Z1928,Z1928⟩,⟨(R u116 Z2921 116),(R Z5856 u127 127),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z500,Z4205,(R Z7590 u28 28),Z500⟩,⟨(R Z1282 u93 93),Z4957,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5507 u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3320,Z6794,Z3320,Z3320⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4426 u102 102),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5042,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2418,(R (R Z5600 u102 102) u109 109),Z2418,Z2418⟩,⟨Z3521,Z6906,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3578,Z6954,(R u1 Z7 1)⟩,⟨(R Z754 u80 80),Z4494,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1585,Z5215,Z1585,Z1585⟩,⟨(R u108 Z2497 108),Z5632,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z189,Z3783,Z7179,Z189⟩,⟨(R (R Z942 u20 20) u23 23),Z4745,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1790,(R (R Z5332 u93 93) u109 109),Z1790,Z1790⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z5742 u102 102) u127 127),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4018 u109 109),(R (R Z7413 u28 28) u80 80),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R Z4875 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5434,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z6731,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,(R Z4272 u102 102),(R Z7692 u28 28),Z547⟩,⟨Z1341,(R Z4980 u102 102),Z1341,Z1341⟩,⟨(R u108 Z2225 108),(R (R Z5531 u93 93) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z7019,(R u65 Z26 65)⟩,⟨Z811,(R Z4547 u102 102),Z811,Z811⟩,⟨Z1641,(R (R Z5234 u93 93) u127 127),Z1641,Z1641⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5657 u102 102),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3831,Z7212,Z290⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4788 u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1840 u44 44),Z5354,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z5802,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z440,(R Z4066 u93 93),(R (R Z7452 u28 28) u80 80),Z440⟩,⟨(R u84 Z1209 84),(R Z4903 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2049,(R Z5453 u127 127),Z2049,Z2049⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6750,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z605,Z4341,(R Z7742 u28 28),Z605⟩,⟨Z1386,Z5000,Z1386,Z1386⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5560 u93 93) u109 109),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3424,Z6860,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3660,(R Z7075 u80 80),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z4642 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),(R Z5259 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,(R (R Z5686 u109 109) u127 127),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R Z7251 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1046 u23 23) u53 53),(R Z4820 u93 93),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u116 Z1860 116),Z5383,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2876 u127 127),(R Z5835 u109 109),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z480,Z4104,(R Z7526 u28 28),Z480⟩,⟨(R u57 Z1244 57),Z4940,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u102 102),(R (R Z5487 u109 109) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6776,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R Z4393 u93 93),Z7779,Z657⟩,⟨(R u84 Z1431 84),(R Z5028 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5585 u93 93) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3489,(R Z6891 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3742,(R Z7130 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4702,Z897,Z897⟩,⟨(R u106 Z1740 106),Z5301,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2656,(R Z5723 u102 102),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),Z3963,(R Z7298 u80 80),(R u7 Z340 7)⟩,⟨Z1107,Z4842,Z1107,Z1107⟩,⟨(R u46 Z1939 46),(R Z5411 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2939 57),Z5866,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,Z4225,(R Z7596 u28 28),Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4961,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2189,(R Z5512 u93 93),Z2189,Z2189⟩,⟨Z3325,Z6799,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),Z4449,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1542 126),Z5054,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2427,(R Z5605 u102 102),Z2427,Z2427⟩,⟨Z3530,Z6910,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R Z6972 u28 28),(R u1 Z14 1)⟩,⟨Z771,(R Z4518 u102 102),Z771,Z771⟩,⟨(R (R Z1603 u93 93) u127 127),Z5220,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),Z5638,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R Z7191 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z4750 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1805,(R Z5337 u93 93),Z1805,Z1805⟩,⟨(R u117 Z2746 117),(R (R Z5751 u102 102) u127 127),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u1 Z404 1),Z4026,(R Z7418 u80 80),(R u1 Z404 1)⟩,⟨(R u71 Z1171 71),Z4883,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z5438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6735,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4287,Z7705,(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),Z4985,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,(R (R Z5536 u93 93) u102 102),Z2235,Z2235⟩,⟨Z3382,(R Z6840 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7045,(R u65 Z30 65)⟩,⟨(R u1 Z821 1),Z4600,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1654,Z5240,Z1654,Z1654⟩,⟨(R u116 Z2589 116),(R (R Z5662 u102 102) u127 127),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z297 u102 102),Z3837,Z7220,(R Z297 u102 102)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4800,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 Z1846 108),Z5358,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2825,(R Z5815 u127 127),Z2825,Z2825⟩⟩,⟨⟨Z454,(R Z4080 u102 102),(R Z7463 u80 80),Z454⟩,⟨(R u84 Z1219 84),Z4924,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2055,(R Z5458 u102 102),Z2055,Z2055⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6754 u28 28),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z621,Z4351,(R Z7748 u28 28),Z621⟩,⟨Z1390,(R Z5005 u102 102),Z1390,Z1390⟩,⟨(R u108 Z2285 108),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3434,Z6868,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,Z7088,(R u65 Z62 65)⟩,⟨Z871,Z4649,Z871,Z871⟩,⟨(R u65 Z1698 65),(R Z5266 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),Z5695,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3883,Z7257,(R u71 Z328 71)⟩,⟨(R Z1070 u93 93),(R (R Z4825 u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5389 u127 127),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5840,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4116,Z7547,(R u106 Z484 106)⟩,⟨(R u57 Z1251 57),Z4946,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2099 57),Z5492,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),(R Z6782 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4397 u93 93),Z7824,(R u46 Z667 46)⟩,⟨(R u84 Z1435 84),(R Z5033 u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2402,(R Z5590 u109 109),Z2402,Z2402⟩,⟨Z3498,Z6895,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,Z7140,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z4722,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1758 106),Z5310,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2665,(R (R Z5727 u102 102) u109 109),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z3976,(R Z7322 u28 28),(R u7 Z344 7)⟩,⟨Z1116,(R Z4848 u127 127),Z1116,Z1116⟩,⟨(R u7 Z1984 7),(R Z5419 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z6713,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,Z4246,Z7609,Z522⟩,⟨Z1317,(R Z4966 u93 93),Z1317,Z1317⟩,⟨Z2209,(R Z5516 u93 93),Z2209,Z2209⟩,⟨Z3335,(R Z6808 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),Z4459,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u93 93),Z5195,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5618,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3547,(R Z6922 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R Z6993 u28 28),(R u1 Z18 1)⟩,⟨Z776,(R Z4527 u102 102),Z776,Z776⟩,⟨Z1614,(R (R Z5224 u93 93) u102 102),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z5645,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3823,(R Z7195 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,Z4772,Z969,Z969⟩,⟨Z1816,(R Z5341 u102 102),Z1816,Z1816⟩,⟨(R u117 Z2761 117),(R Z5791 u109 109),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4042,(R Z7436 u80 80),(R u65 Z421 65)⟩,⟨Z1182,(R Z4888 u127 127),Z1182,Z1182⟩,⟨Z2033,(R Z5443 u102 102),Z2033,Z2033⟩,⟨(R u121 Z3046 121),Z6740,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 Z576 108),Z4302,Z7715,(R u108 Z576 108)⟩,⟨Z1373,(R Z4990 u127 127),Z1373,Z1373⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3388,(R Z6845 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7058 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4618 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1658 u80 80),(R Z5246 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2599 116),Z5675,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3859,Z7229,(R u7 Z310 7)⟩,⟨(R u84 Z1013 84),Z4810,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5365 u102 102) u109 109),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R Z2848 u23 23) u53 53),(R Z5820 u109 109),(R (R Z2848 u23 23) u53 53),(R (R Z2848 u23 23) u53 53)⟩⟩,⟨⟨(R Z465 u42 42),Z4093,(R Z7471 u80 80),(R Z465 u42 42)⟩,⟨(R u84 Z1225 84),(R Z4929 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2074,(R (R Z5463 u102 102) u127 127),Z2074,Z2074⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6759,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4368 u127 127),(R Z7754 u28 28),(R Z646 u93 93)⟩,⟨Z1421,(R Z5010 u102 102),Z1421,Z1421⟩,⟨(R u46 Z2299 46),(R Z5572 u93 93),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3445,Z6882,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,Z7102,(R u65 Z66 65)⟩,⟨Z883,Z4655,Z883,Z883⟩,⟨(R u65 Z1704 65),Z5279,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),Z5705,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3895,Z7262,(R u71 Z332 71)⟩,⟨Z1082,Z4831,Z1082,Z1082⟩,⟨(R Z1897 u53 53),(R Z5394 u109 109),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2910 116),Z5850,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z493,Z4193,Z7579,Z493⟩,⟨(R u121 Z1270 121),(R Z4952 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5500,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3315 u127 127),(R Z6786 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z686,(R (R Z4418 u93 93) u127 127),Z686,Z686⟩,⟨Z1461,Z5037,Z1461,Z1461⟩,⟨Z2409,Z5595,Z2409,Z2409⟩,⟨Z3505,(R Z6902 u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z156,Z3760,Z7152,Z156⟩,⟨Z908,Z4734,Z908,Z908⟩,⟨Z1768,(R Z5316 u102 102),Z1768,Z1768⟩,⟨(R u116 Z2697 116),(R Z5732 u102 102),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3994 u93 93),(R Z7356 u28 28),(R u71 Z366 71)⟩,⟨Z1123,(R Z4853 u102 102),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z5424 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z535,(R Z4258 u93 93),(R Z7645 u28 28),Z535⟩,⟨Z1326,(R (R Z4971 u93 93) u109 109),Z1326,Z1326⟩,⟨(R u108 Z2216 108),(R (R Z5521 u93 93) u102 102),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3351,Z6815,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R Z4468 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1557,Z5202,Z1557,Z1557⟩,⟨Z2454,Z5623,Z2454,Z2454⟩,⟨Z3564,(R Z6933 u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z6940 u80 80),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R Z4482 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1574 u23 23),Z5209,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5629 u109 109),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R Z166 u20 20),Z3778,Z7166,(R Z166 u20 20)⟩,⟨Z932,Z4742,Z932,Z932⟩,⟨Z1787,(R Z5327 u93 93),Z1787,Z1787⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5738 u102 102),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4004,(R Z7404 u80 80),(R u1 Z389 1)⟩,⟨Z1128,(R Z4868 u109 109),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R (R Z5430 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6724,Z3018,Z3018⟩⟩,⟨⟨Z544,Z4266,(R Z7688 u28 28),Z544⟩,⟨(R Z1338 u122 122),(R Z4977 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 Z2222 108),(R Z5527 u93 93),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3359,Z6830,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7000 u28 28),(R u65 Z23 65)⟩,⟨Z782,(R Z4544 u102 102),Z782,Z782⟩,⟨Z1634,(R Z5230 u93 93),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5654 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z269,Z3828,Z7204,Z269⟩,⟨(R u84 Z1002 84),Z4781,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z5350,Z1825,Z1825⟩,⟨(R (R u117 Z2771 117) u125 125),Z5797,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4061,(R (R Z7447 u28 28) u80 80),(R u65 Z430 65)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z4897 u127 127),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨Z2044,Z5449,Z2044,Z2044⟩,⟨(R u121 Z3060 121),Z6747,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u108 Z592 108),Z4322,(R Z7738 u28 28),(R u108 Z592 108)⟩,⟨Z1381,Z4996,Z1381,Z1381⟩,⟨(R u108 Z2277 108),(R Z5557 u93 93),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3417,Z6853,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R (R Z7072 u28 28) u80 80),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z4630 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z5252,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z5681 u109 109),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z320 71),Z3864,(R Z7248 u28 28),(R u71 Z320 71)⟩,⟨Z1023,(R (R Z4815 u93 93) u102 102),Z1023,Z1023⟩,⟨Z1857,(R Z5371 u102 102),Z1857,Z1857⟩,⟨(R u117 Z2855 117),(R (R Z5827 u109 109) u127 127),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z477,Z4100,(R Z7522 u28 28),Z477⟩,⟨Z1235,(R Z4936 u127 127),Z1235,Z1235⟩,⟨(R Z2079 u102 102),(R Z5482 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3231,Z6771,Z3231,Z3231⟩⟩,⟨⟨Z653,(R Z4386 u93 93),Z7769,Z653⟩,⟨Z1427,Z5024,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5579 u93 93),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,Z7123,(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R Z4670 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1728,(R Z5290 u109 109),Z1728,Z1728⟩,⟨Z2651,(R Z5719 u102 102),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z3939,Z7273,(R u7 Z337 7)⟩,⟨Z1103,(R Z4837 u127 127),Z1103,Z1103⟩,⟨Z1931,(R Z5402 u127 127),Z1931,Z1931⟩,⟨(R u116 Z2923 116),Z5860,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z503,(R Z4210 u102 102),(R Z7591 u28 28),Z503⟩,⟨Z1288,(R Z4958 u109 109),Z1288,Z1288⟩,⟨(R u106 Z2171 106),(R Z5508 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3321,Z6795,Z3321,Z3321⟩⟩,⟨⟨(R Z703 u110 110),Z4434,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1473 u61 61),Z5044,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2420,(R Z5601 u102 102),Z2420,Z2420⟩,⟨Z3522,(R Z6907 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R Z6961 u28 28),(R u1 Z11 1)⟩,⟨Z764,Z4502,Z764,Z764⟩,⟨(R Z1600 u93 93),Z5216,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2504 u80 80) u110 110),Z5633,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨Z194,Z3784,Z7183,Z194⟩,⟨(R Z943 u23 23),Z4746,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1791,(R Z5333 u93 93),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5745 u102 102),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4020 u109 109),(R Z7414 u80 80),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z4876 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5435 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6732,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,Z4278,(R Z7694 u28 28),Z548⟩,⟨Z1355,Z4982,Z1355,Z1355⟩,⟨Z2226,(R (R Z5533 u93 93) u102 102),Z2226,Z2226⟩,⟨Z3376,Z6836,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3632,Z7028,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z4550 u102 102) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1643,Z5235,Z1643,Z1643⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5658 u102 102),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z294,Z3832,(R Z7217 u28 28),Z294⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4791 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5355 u109 109),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z2809 126),Z5804,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z443,Z4069,(R Z7454 u80 80),Z443⟩,⟨Z1210,Z4921,Z1210,Z1210⟩,⟨Z2052,(R Z5455 u102 102),Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6751,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4342,(R Z7743 u28 28),Z609⟩,⟨Z1387,(R Z5001 u127 127),Z1387,Z1387⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5561 u93 93) u109 109),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3425,Z6862,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7077 u80 80),(R u1 Z43 1)⟩,⟨Z859,(R Z4643 u109 109),Z859,Z859⟩,⟨(R u65 Z1692 65),(R (R Z5260 u102 102) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),Z5688,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3880,(R Z7252 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1049 u23 23) u53 53),(R Z4821 u93 93),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5384,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2878,(R (R Z5836 u109 109) u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u106 Z481 106),Z4110,(R Z7528 u28 28),(R u106 Z481 106)⟩,⟨(R u57 Z1245 57),(R Z4941 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6779 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4394 u93 93),Z7788,(R u46 Z659 46)⟩,⟨Z1432,(R Z5029 u109 109),Z1432,Z1432⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5586 u93 93) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3491,Z6892,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3743,(R Z7132 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4703,Z899,Z899⟩,⟨(R u106 Z1746 106),(R Z5302 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2657,(R (R Z5724 u102 102) u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z3967,(R Z7299 u80 80),(R u7 Z341 7)⟩,⟨Z1108,Z4844,Z1108,Z1108⟩,⟨(R Z1947 u54 54),Z5415,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2941 57),(R Z5867 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z515,Z4226,Z7602,Z515⟩,⟨(R (R Z1312 u28 28) u58 58),Z4963,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2200,(R (R Z5513 u93 93) u109 109),Z2200,Z2200⟩,⟨Z3326,Z6801,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),Z4450,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1544 126),(R Z5055 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,(R Z5606 u102 102),Z2432,Z2432⟩,⟨Z3531,Z6912,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R Z6982 u28 28),(R u1 Z15 1)⟩,⟨Z773,(R (R Z4523 u102 102) u109 109),Z773,Z773⟩,⟨(R Z1604 u127 127),(R Z5221 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2516 57),Z5641,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3818,(R (R Z7192 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),Z4769,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1813,(R Z5338 u93 93),Z1813,Z1813⟩,⟨(R u117 Z2748 117),(R (R Z5752 u102 102) u127 127),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z405 1),Z4028,(R Z7420 u80 80),(R u1 Z405 1)⟩,⟨(R u71 Z1172 71),Z4884,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5440,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6737,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4291,Z7707,(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),Z4986,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,(R (R Z5537 u93 93) u102 102),Z2241,Z2241⟩,⟨Z3384,(R Z6841 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7046,(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4602,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1655 u80 80),Z5242,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2590 116),(R Z5672 u109 109),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3840,Z7222,(R Z298 u102 102)⟩,⟨(R u84 Z1010 84),Z4801,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1847 116),Z5360,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2830,(R Z5816 u127 127),Z2830,Z2830⟩⟩,⟨⟨Z461,Z4086,(R Z7465 u80 80),Z461⟩,⟨(R u84 Z1220 84),Z4925,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2061,(R Z5459 u102 102),Z2061,Z2061⟩,⟨(R u108 Z3107 108),Z6755,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z623,Z4358,(R Z7749 u28 28),Z623⟩,⟨Z1391,(R Z5006 u102 102),Z1391,Z1391⟩,⟨(R u108 Z2287 108),(R Z5566 u93 93),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3437,Z6869,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,Z7090,(R u65 Z63 65)⟩,⟨Z873,Z4650,Z873,Z873⟩,⟨(R u65 Z1700 65),(R (R Z5267 u102 102) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),Z5696,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3884,Z7258,(R u71 Z329 71)⟩,⟨Z1076,Z4826,Z1076,Z1076⟩,⟨Z1871,(R Z5390 u109 109),Z1871,Z1871⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z5842 u127 127),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4120 u127 127),Z7549,(R u106 Z485 106)⟩,⟨(R u57 Z1253 57),Z4947,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2105 u42 42),(R Z5493 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3304 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4399 u93 93),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1437 84),(R Z5034 u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2403,Z5591,Z2403,Z2403⟩,⟨Z3500,Z6896,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,Z7145,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),(R Z4729 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1761 u102 102),(R Z5311 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2693 116),(R (R Z5729 u102 102) u109 109),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3982,(R Z7333 u28 28),(R u71 Z361 71)⟩,⟨Z1118,(R Z4850 u102 102),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R (R Z5420 u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6714,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z523,(R Z4249 u127 127),Z7613,Z523⟩,⟨Z1319,(R Z4967 u93 93),Z1319,Z1319⟩,⟨(R Z2210 u44 44),(R Z5518 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3337,Z6810,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4462,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5196,Z1553,Z1553⟩,⟨(R (R Z2451 u109 109) u127 127),Z5619,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3548,Z6923,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3612,(R Z6994 u28 28),(R u65 Z19 65)⟩,⟨Z777,(R Z4528 u102 102),Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5226 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5646 u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3824,(R Z7196 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z4773 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1817,Z5343,Z1817,Z1817⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z5793 u109 109),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4046 u127 127),(R Z7437 u80 80),(R u65 Z422 65)⟩,⟨Z1196,Z4889,Z1196,Z1196⟩,⟨Z2035,Z5445,Z2035,Z2035⟩,⟨(R u121 Z3047 121),Z6741,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u108 Z581 108),Z4306,(R Z7733 u28 28),(R u108 Z581 108)⟩,⟨Z1374,(R Z4991 u102 102),Z1374,Z1374⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5551 u93 93) u109 109),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3390,(R Z6847 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7059,Z35⟩,⟨(R u65 Z843 65),(R Z4621 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5247 u102 102),Z1659,Z1659⟩,⟨(R u116 Z2602 116),Z5677,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3860,Z7231,(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4811,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u108 Z1853 108),(R Z5366 u102 102),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2849 u23 23) u53 53),(R Z5821 u109 109),(R (R Z2849 u23 23) u53 53),(R (R Z2849 u23 23) u53 53)⟩⟩,⟨⟨(R u106 Z470 106),Z4094,(R Z7478 u80 80),(R u106 Z470 106)⟩,⟨(R u84 Z1226 84),Z4930,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2075,Z5474,Z2075,Z2075⟩,⟨(R u126 Z3201 126),Z6761,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4371 u93 93),(R Z7758 u28 28),(R (R Z649 u93 93) u109 109)⟩,⟨(R u84 Z1422 84),(R (R Z5011 u102 102) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u46 Z2302 46),(R Z5574 u93 93),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3446,Z6884,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,Z7104,(R u65 Z67 65)⟩,⟨Z884,Z4662,Z884,Z884⟩,⟨Z1706,(R Z5284 u127 127),Z1706,Z1706⟩,⟨(R u116 Z2646 116),(R Z5706 u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3899,Z7265,(R u71 Z333 71)⟩,⟨Z1088,Z4832,Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5395 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2911 116),(R Z5851 u127 127),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z496,Z4195,Z7581,Z496⟩,⟨(R u121 Z1271 121),Z4953,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z5501,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z6787 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z695,(R (R Z4420 u93 93) u127 127),Z695,Z695⟩,⟨(R (R Z1469 u30 30) u61 61),Z5039,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2411,Z5596,Z2411,Z2411⟩,⟨Z3506,Z6903,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7153,Z159⟩,⟨Z909,Z4735,Z909,Z909⟩,⟨Z1770,(R Z5319 u109 109),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5733 u102 102),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3998,(R Z7357 u28 28),(R u71 Z367 71)⟩,⟨Z1124,(R Z4854 u102 102),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R Z5425 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6719,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z538,(R Z4259 u93 93),(R Z7647 u28 28),Z538⟩,⟨Z1328,(R Z4972 u93 93),Z1328,Z1328⟩,⟨(R u108 Z2217 108),(R Z5523 u93 93),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3352,Z6818,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),(R Z4470 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,Z5205,Z1560,Z1560⟩,⟨(R u46 Z2456 46),(R Z5624 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3566,(R (R Z6936 u28 28) u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z6941 u80 80),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4486,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1579 u23 23),Z5210,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u108 Z2485 108),(R Z5630 u109 109),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u84 Z179 84),Z3780,(R Z7173 u80 80),(R u84 Z179 84)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4743 u109 109),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1788,(R Z5328 u93 93),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5740 u102 102),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4006 u102 102),(R Z7406 u80 80),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z4869,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5431,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z6726,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z545,(R Z4269 u102 102),(R Z7689 u28 28),Z545⟩,⟨(R Z1339 u122 122),(R (R Z4978 u93 93) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2223 108),(R Z5529 u93 93),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3372,Z6831,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3617,Z7002,(R u65 Z24 65)⟩,⟨Z783,(R Z4545 u102 102),Z783,Z783⟩,⟨Z1637,(R Z5232 u93 93),Z1637,Z1637⟩,⟨Z2560,(R (R Z5655 u102 102) u109 109),Z2560,Z2560⟩⟩,⟨⟨Z270,Z3829,(R Z7205 u28 28),Z270⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4782,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1831,(R Z5351 u127 127),Z1831,Z1831⟩,⟨(R u126 (R u117 Z2800 117) 126),Z5799,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4062,(R (R Z7448 u28 28) u80 80),(R u65 Z431 65)⟩,⟨(R (R Z1205 u20 20) u23 23),Z4901,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2047,Z5451,Z2047,Z2047⟩,⟨(R Z3069 u127 127),Z6748,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4326 u102 102),(R Z7740 u28 28),(R Z593 u80 80)⟩,⟨Z1384,Z4997,Z1384,Z1384⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5558 u93 93) u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3418,Z6856,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z7073 u80 80),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4638 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z5253,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2629,(R Z5684 u109 109),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z321 71),Z3866,(R Z7249 u28 28),(R u71 Z321 71)⟩,⟨Z1028,(R Z4817 u93 93),Z1028,Z1028⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5372 u102 102) u127 127),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u117 Z2863 117),(R Z5830 u109 109),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z478,Z4102,(R Z7523 u28 28),Z478⟩,⟨(R u57 Z1239 57),(R Z4938 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u102 102),(R Z5483 u109 109),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6772,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z654,(R (R Z4391 u93 93) u109 109),Z7771,Z654⟩,⟨(R u84 Z1428 84),Z5026,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5580 u93 93) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7128 u28 28),Z88⟩,⟨(R u84 Z894 84),Z4686,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1734 u42 42),(R (R Z5291 u109 109) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2652,(R Z5720 u102 102),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z3947,Z7275,(R u7 Z338 7)⟩,⟨Z1104,(R Z4838 u102 102),Z1104,Z1104⟩,⟨(R u46 Z1935 46),Z5403,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2924,(R Z5861 u127 127),Z2924,Z2924⟩⟩,⟨⟨Z509,Z4218,(R Z7592 u28 28),Z509⟩,⟨Z1296,Z4959,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5509 u93 93),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3322,Z6797,Z3322,Z3322⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z4438 u109 109),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u126 Z1539 126),(R Z5046 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2423,(R Z5602 u102 102),Z2423,Z2423⟩,⟨Z3524,Z6908,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z6964,(R u1 Z12 1)⟩,⟨Z769,Z4506,Z769,Z769⟩,⟨(R (R Z1601 u93 93) u127 127),Z5217,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2507,Z5636,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R Z7188 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z944 84),Z4748,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1799,(R Z5334 u93 93),Z1799,Z1799⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z5746 u102 102) u127 127),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4022,(R Z7415 u80 80),(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),(R Z4881 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z5436,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6733 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z551,(R Z4284 u109 109),(R Z7696 u28 28),Z551⟩,⟨Z1358,(R Z4983 u109 109),Z1358,Z1358⟩,⟨Z2233,(R (R (R Z5534 u93 93) u102 102) u109 109),Z2233,Z2233⟩,⟨Z3378,Z6838,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7040,(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4590 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1650,(R Z5236 u102 102),Z1650,Z1650⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5660 u102 102),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z295 u102 102),Z3833,Z7218,(R Z295 u102 102)⟩,⟨(R u84 Z1007 84),Z4796,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5356,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z2813 126),(R Z5810 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z446,Z4074,(R Z7460 u80 80),Z446⟩,⟨(R u84 Z1213 84),Z4922,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2053,(R (R Z5456 u102 102) u109 109),Z2053,Z2053⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6752,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4344,(R Z7745 u28 28),Z615⟩,⟨Z1388,(R Z5003 u102 102),Z1388,Z1388⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5563 u93 93) u109 109),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3427,Z6864,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7079 u80 80),(R u1 Z44 1)⟩,⟨Z864,(R (R Z4645 u109 109) u127 127),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5261 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),Z5691,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3881,(R Z7254 u28 28),(R u71 Z326 71)⟩,⟨(R u117 Z1056 117),(R Z4823 u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 Z1862 108),Z5387,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2888,(R (R Z5837 u109 109) u127 127),Z2888,Z2888⟩⟩,⟨⟨(R u106 Z482 106),Z4112,Z7536,(R u106 Z482 106)⟩,⟨(R u57 Z1248 57),(R Z4944 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5489,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3301 126),(R Z6780 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z663,(R Z4395 u93 93),Z7798,Z663⟩,⟨Z1433,(R Z5030 u109 109),Z1433,Z1433⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5587 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3493,Z6893,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R Z7134 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R Z4706 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u106 Z1752 106),Z5305,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,(R (R Z5725 u102 102) u109 109),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R Z3971 u127 127),(R Z7300 u80 80),(R u7 Z342 7)⟩,⟨Z1110,Z4846,Z1110,Z1110⟩,⟨Z1977,(R Z5416 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z5868 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z518,Z4230,Z7605,Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4964,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z5514 u93 93),Z2204,Z2204⟩,⟨Z3328,Z6805,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z713 7),Z4451,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1545 126),(R Z5056 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5607 u102 102) u127 127),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3545,Z6916,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3608,Z6984,(R u1 Z16 1)⟩,⟨Z774,(R (R Z4524 u102 102) u109 109),Z774,Z774⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5222 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5642 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3821,(R Z7193 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),(R Z4770 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1814,(R (R Z5339 u93 93) u127 127),Z1814,Z1814⟩,⟨(R u117 Z2757 117),(R Z5789 u109 109),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4030,(R Z7427 u80 80),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z4886,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5441,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6738 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4294,Z7709,(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z4988,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5539 u93 93) u102 102),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3385,(R Z6842 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7048,(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z4610,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1656 u80 80),Z5244,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2596,Z5673,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z3854,Z7224,(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4802 u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u108 Z1849 108),(R Z5362 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2833,(R Z5817 u109 109),Z2833,Z2833⟩⟩,⟨⟨(R Z462 u42 42),(R Z4090 u109 109),(R Z7467 u80 80),(R Z462 u42 42)⟩,⟨(R u84 Z1221 84),(R Z4926 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2064,(R Z5461 u102 102),Z2064,Z2064⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6756,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨Z625,Z4362,(R Z7751 u28 28),Z625⟩,⟨Z1392,(R Z5007 u102 102),Z1392,Z1392⟩,⟨(R u108 Z2288 108),(R Z5570 u93 93),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3441,Z6875,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R Z7097 u28 28),(R u65 Z64 65)⟩,⟨Z881,Z4651,Z881,Z881⟩,⟨(R u65 Z1701 65),(R Z5277 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),(R Z5697 u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3885,Z7259,(R u71 Z330 71)⟩,⟨Z1077,(R Z4827 u102 102),Z1077,Z1077⟩,⟨Z1893,(R Z5391 u109 109),Z1893,Z1893⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5845,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4189,(R Z7568 u28 28),(R u106 Z486 106)⟩,⟨(R u57 Z1254 57),Z4949,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5496,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3305 126),(R Z6784 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z683,(R Z4403 u93 93),Z683,Z683⟩,⟨(R u84 Z1438 84),(R (R Z5035 u109 109) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2404,Z5592,Z2404,Z2404⟩,⟨Z3501,Z6898,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,Z7147,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),(R Z4730 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,(R Z5312 u127 127),Z1765,Z1765⟩,⟨(R u116 Z2695 116),(R (R Z5730 u102 102) u109 109),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3986,(R Z7353 u28 28),(R u71 Z363 71)⟩,⟨Z1119,(R (R Z4851 u102 102) u109 109),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z5422 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6715,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z525,(R Z4251 u127 127),Z7615,Z525⟩,⟨Z1320,(R (R Z4968 u93 93) u102 102),Z1320,Z1320⟩,⟨(R Z2212 u44 44),(R Z5519 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,Z6811,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R Z4466 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,(R Z5197 u102 102),Z1554,Z1554⟩,⟨(R Z2452 u127 127),Z5620,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3550,Z6924,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R Z6995 u28 28),(R u65 Z20 65)⟩,⟨Z779,(R Z4531 u102 102),Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5227 u93 93) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5650,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3825,(R Z7197 u80 80),Z247⟩,⟨(R u84 Z998 84),(R Z4776 u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1818,(R Z5344 u109 109),Z1818,Z1818⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z5794 u109 109),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4056,(R (R Z7444 u28 28) u80 80),(R u65 Z424 65)⟩,⟨Z1197,Z4891,Z1197,Z1197⟩,⟨Z2036,(R Z5446 u109 109),Z2036,Z2036⟩,⟨(R u121 Z3048 121),Z6742,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4310 u127 127),(R Z7734 u28 28),(R u108 Z582 108)⟩,⟨Z1375,Z4993,Z1375,Z1375⟩,⟨(R u108 Z2274 108),(R Z5552 u93 93),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3412,Z6848,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7060,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4623 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5249,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u122 122),Z5678,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z3861,(R Z7238 u28 28),(R (R u7 Z317 7) u23 23)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4812 u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1854 116),(R Z5367 u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2850 u23 23),(R (R Z5822 u109 109) u127 127),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z472,Z4095,(R Z7482 u80 80),Z472⟩,⟨(R u84 Z1227 84),Z4932,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2076,Z5479,Z2076,Z2076⟩,⟨(R u126 Z3203 126),Z6763,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4374 u93 93),(R Z7760 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨Z1423,(R Z5021 u109 109),Z1423,Z1423⟩,⟨Z2308,(R Z5575 u93 93),Z2308,Z2308⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7111,(R u65 Z68 65)⟩,⟨(R Z885 u20 20),Z4665,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1712,(R Z5285 u109 109),Z1712,Z1712⟩,⟨(R u116 Z2647 116),(R Z5707 u127 127),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z334,Z3915,Z7267,Z334⟩,⟨(R (R Z1098 u30 30) u54 54),Z4833,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5396 u109 109) u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u116 Z2916 116),(R Z5852 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z497,(R Z4197 u93 93),(R Z7588 u28 28),Z497⟩,⟨(R u121 Z1276 121),Z4954,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R Z5502 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R Z6788 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z4422,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5040,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2412,(R Z5597 u127 127),Z2412,Z2412⟩,⟨Z3517,Z6904,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,Z7155,(R Z162 u20 20)⟩,⟨Z910,(R Z4737 u93 93),Z910,Z910⟩,⟨Z1771,Z5320,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5735 u102 102),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4001,(R Z7359 u28 28),(R u71 Z370 71)⟩,⟨Z1125,(R Z4856 u102 102),Z1125,Z1125⟩,⟨(R u7 Z1995 7),(R Z5426 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6720,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z540,Z4262,(R Z7649 u28 28),Z540⟩,⟨Z1331,(R Z4973 u93 93),Z1331,Z1331⟩,⟨(R u108 Z2219 108),(R (R Z5524 u93 93) u109 109),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3353,Z6821,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),Z4477,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1563,Z5206,Z1563,Z1563⟩,⟨(R u46 Z2458 46),(R Z5625 u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3568,(R Z6937 u80 80),Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,(R Z6945 u80 80),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4490,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1584,(R Z5211 u102 102),Z1584,Z1584⟩,⟨(R u108 Z2486 108),(R (R Z5631 u109 109) u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3782,(R Z7178 u28 28),(R u84 Z186 84)⟩,⟨(R (R Z940 u20 20) u23 23),Z4744,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1789,(R (R Z5329 u93 93) u102 102),Z1789,Z1789⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5741 u102 102),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4014,(R Z7411 u80 80),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),Z4873,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R Z5432 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z6728,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,(R Z4271 u102 102),(R Z7690 u28 28),Z546⟩,⟨(R Z1340 u122 122),Z4979,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2224 108),(R Z5530 u93 93),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3373,Z6832,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,Z7006,(R u65 Z25 65)⟩,⟨Z784,(R Z4546 u102 102),Z784,Z784⟩,⟨Z1639,(R Z5233 u93 93),Z1639,Z1639⟩,⟨Z2570,(R Z5656 u102 102),Z2570,Z2570⟩⟩,⟨⟨Z287,Z3830,Z7210,Z287⟩,⟨(R u84 Z1004 84),(R Z4783 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5352 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z5800,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z436,(R Z4065 u93 93),(R (R Z7450 u28 28) u80 80),Z436⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z4902 u127 127),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2048,Z5452,Z2048,Z2048⟩,⟨Z3071,(R Z6749 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z599,Z4334,(R Z7741 u28 28),Z599⟩,⟨Z1385,Z4999,Z1385,Z1385⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5559 u93 93) u109 109),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3422,Z6858,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R Z7074 u80 80),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4640 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),(R Z5257 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,(R Z5685 u109 109),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),Z3868,(R Z7250 u28 28),(R u71 Z322 71)⟩,⟨(R Z1044 u23 23),(R (R Z4818 u93 93) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u108 Z1859 108),(R Z5382 u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u117 Z2864 117),(R (R Z5831 u109 109) u127 127),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u106 Z479 106),Z4103,(R Z7524 u28 28),(R u106 Z479 106)⟩,⟨(R u57 Z1242 57),Z4939,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,(R Z5486 u109 109),Z2081,Z2081⟩,⟨(R (R Z3233 u61 61) u64 64),Z6774,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4392 u93 93) u109 109),Z7777,(R u46 Z656 46)⟩,⟨(R u84 Z1429 84),Z5027,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5584 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3488,Z6890,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R Z7129 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z4698,Z895,Z895⟩,⟨(R Z1736 u42 42),(R Z5297 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2655,(R Z5722 u102 102),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),Z3955,(R (R Z7297 u28 28) u80 80),(R u7 Z339 7)⟩,⟨Z1105,(R Z4841 u109 109),Z1105,Z1105⟩,⟨Z1937,(R Z5407 u127 127),Z1937,Z1937⟩,⟨Z2928,(R Z5862 u127 127),Z2928,Z2928⟩⟩,⟨⟨Z512,(R Z4221 u109 109),(R Z7594 u28 28),Z512⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4960,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5510 u93 93) u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨Z705,Z4442,Z705,Z705⟩,⟨(R u126 Z1541 126),(R Z5050 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,(R Z5603 u102 102),Z2425,Z2425⟩,⟨Z3528,Z6909,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z6965,(R u1 Z13 1)⟩,⟨Z770,(R Z4510 u127 127),Z770,Z770⟩,⟨(R (R Z1602 u93 93) u127 127),Z5219,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z5637 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,(R Z7189 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),Z4749,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1803,(R Z5335 u93 93),Z1803,Z1803⟩,⟨(R u116 Z2713 116),(R Z5750 u102 102),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4024,(R Z7416 u80 80),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),(R (R Z4882 u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z5437,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6734,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z557,Z4286,Z7698,Z557⟩,⟨Z1361,Z4984,Z1361,Z1361⟩,⟨Z2234,(R (R Z5535 u93 93) u102 102),Z2234,Z2234⟩,⟨Z3380,(R Z6839 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7043 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z819 1),Z4594,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1653 u80 80),(R Z5239 u109 109),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5661 u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z296 u102 102),Z3835,Z7219,(R Z296 u102 102)⟩,⟨(R u84 Z1008 84),(R Z4799 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1845,Z5357,Z1845,Z1845⟩,⟨(R u126 Z2816 126),Z5814,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z452,(R Z4078 u102 102),(R Z7461 u80 80),Z452⟩,⟨Z1217,(R Z4923 u93 93),Z1217,Z1217⟩,⟨Z2054,(R Z5457 u102 102),Z2054,Z2054⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6753,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,Z4350,(R Z7747 u28 28),Z620⟩,⟨Z1389,(R (R Z5004 u102 102) u109 109),Z1389,Z1389⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5564 u93 93) u109 109),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3428,Z6866,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R Z7085 u28 28),(R u1 Z45 1)⟩,⟨Z869,(R (R Z4646 u109 109) u127 127),Z869,Z869⟩,⟨(R u65 Z1695 65),(R Z5263 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),(R Z5692 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3882,(R Z7256 u28 28),(R u71 Z327 71)⟩,⟨(R u117 Z1062 117),(R Z4824 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u116 Z1863 116),Z5388,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5838,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4114,Z7541,Z483⟩,⟨(R u57 Z1250 57),Z4945,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),Z5491,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3302 126),(R Z6781 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4396 u93 93),Z7800,(R u46 Z665 46)⟩,⟨(R u84 Z1434 84),(R Z5031 u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2401,Z5589,Z2401,Z2401⟩,⟨Z3495,Z6894,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3749,Z7138,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R Z4707 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1753 106),(R Z5306 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2659,(R (R Z5726 u102 102) u109 109),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z3974,(R Z7302 u80 80),(R u7 Z343 7)⟩,⟨Z1114,Z4847,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z5417 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z5872 u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4234,Z7607,Z519⟩,⟨Z1315,(R Z4965 u127 127),Z1315,Z1315⟩,⟨Z2207,(R Z5515 u93 93),Z2207,Z2207⟩,⟨Z3333,Z6807,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z714 7),Z4457,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),(R Z5194 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u109 109),(R Z5617 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3546,(R Z6917 u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,(R Z6992 u28 28),(R u1 Z17 1)⟩,⟨Z775,(R Z4526 u102 102),Z775,Z775⟩,⟨Z1606,(R Z5223 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z5644,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3822,(R Z7194 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),Z4771,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1815,Z5340,Z1815,Z1815⟩,⟨(R u117 Z2758 117),(R Z5790 u109 109),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4038,(R (R Z7434 u28 28) u80 80),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z4887,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5442 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6739,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4295,Z7713,(R (R Z572 u28 28) u44 44)⟩,⟨Z1370,Z4989,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5540 u93 93) u102 102),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3386,(R Z6843 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7050,(R u65 Z33 65)⟩,⟨(R u1 Z827 1),Z4614,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1657 u80 80),Z5245,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2598 116),Z5674,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3858,Z7227,(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4807,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1850 116),(R Z5364 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2842,(R Z5818 u109 109),Z2842,Z2842⟩⟩,⟨⟨(R Z464 u42 42),(R Z4092 u109 109),(R Z7469 u80 80),(R Z464 u42 42)⟩,⟨Z1223,Z4928,Z1223,Z1223⟩,⟨Z2073,(R Z5462 u102 102),Z2073,Z2073⟩,⟨(R u108 Z3116 108),Z6757,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z626,(R Z4366 u127 127),(R Z7753 u28 28),Z626⟩,⟨Z1393,(R Z5009 u102 102),Z1393,Z1393⟩,⟨(R u108 Z2293 108),(R (R Z5571 u93 93) u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3443,Z6877,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z7100,(R u65 Z65 65)⟩,⟨Z882,Z4654,Z882,Z882⟩,⟨(R u65 Z1703 65),Z5278,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2644 116),(R Z5701 u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3886,Z7260,(R u71 Z331 71)⟩,⟨Z1079,Z4829,Z1079,Z1079⟩,⟨(R Z1894 u53 53),(R Z5392 u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2909 116),(R Z5846 u127 127),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z487,Z4191,(R Z7578 u28 28),Z487⟩,⟨(R u121 Z1265 121),(R Z4951 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5498 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3306 126),(R Z6785 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z684,(R Z4414 u93 93),Z684,Z684⟩,⟨Z1443,Z5036,Z1443,Z1443⟩,⟨Z2407,Z5593,Z2407,Z2407⟩,⟨Z3503,Z6900,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7149,Z141⟩,⟨(R u84 Z906 84),(R Z4731 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1767,Z5315,Z1767,Z1767⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3990,(R Z7355 u28 28),(R u71 Z364 71)⟩,⟨Z1121,(R Z4852 u102 102),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R Z6716 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z529,Z4254,(R Z7643 u28 28),Z529⟩,⟨Z1322,(R Z4970 u93 93),Z1322,Z1322⟩,⟨(R Z2213 u44 44),(R (R Z5520 u93 93) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3341,Z6813,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R Z4467 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,(R Z5200 u109 109),Z1556,Z1556⟩,⟨(R (R Z2453 u109 109) u127 127),Z5622,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3563,Z6925,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R Z6996 u28 28),(R u65 Z21 65)⟩,⟨Z780,(R Z4535 u102 102),Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5228 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5651 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3826,(R Z7199 u80 80),Z267⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4777,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1819,Z5347,Z1819,Z1819⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z5795 u109 109) u127 127),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4058,(R (R Z7445 u28 28) u80 80),(R u65 Z427 65)⟩,⟨Z1198,Z4892,Z1198,Z1198⟩,⟨Z2041,Z5447,Z2041,Z2041⟩,⟨(R u121 Z3058 121),Z6743,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4311 u127 127),(R Z7735 u28 28),(R u108 Z587 108)⟩,⟨Z1378,(R Z4994 u109 109),Z1378,Z1378⟩,⟨(R u108 Z2275 108),(R Z5553 u93 93),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3413,Z6849,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,Z7061,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z4624 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R Z5250 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z5679 u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z3862,Z7241,(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4813 u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 Z1855 108),(R Z5368 u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2851 u23 23) u53 53),(R Z5825 u109 109),(R (R Z2851 u23 23) u53 53),(R (R Z2851 u23 23) u53 53)⟩⟩,⟨⟨(R u106 Z473 106),Z4096,(R Z7491 u28 28),(R u106 Z473 106)⟩,⟨Z1228,Z4934,Z1228,Z1228⟩,⟨(R Z2077 u102 102),(R Z5480 u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3208 126),(R Z6764 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4375 u93 93),(R Z7762 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨(R u84 Z1425 84),Z5022,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R (R Z5576 u93 93) u127 127),Z2310,Z2310⟩,⟨Z3469,(R Z6886 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R Z7118 u28 28),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),Z4666,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1715,(R Z5287 u109 109),Z1715,Z1715⟩,⟨(R u116 Z2648 116),(R (R Z5717 u102 102) u109 109),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3923,Z7269,(R u7 Z335 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4835,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,Z5397,Z1925,Z1925⟩,⟨Z2920,Z5855,Z2920,Z2920⟩⟩,⟨⟨Z499,(R Z4199 u93 93),(R Z7589 u28 28),Z499⟩,⟨(R u121 Z1277 121),(R Z4955 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5506,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3319,(R Z6790 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4423,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5041 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2413,(R Z5599 u102 102),Z2413,Z2413⟩,⟨Z3519,Z6905,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z163,Z3775,Z7158,Z163⟩,⟨Z915,Z4739,Z915,Z915⟩,⟨Z1773,Z5321,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5736 u102 102),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R Z386 u80 80),Z4002,(R Z7398 u80 80),(R Z386 u80 80)⟩,⟨Z1126,(R Z4857 u102 102),Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R Z5428 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R Z6721 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z541,Z4263,(R Z7651 u28 28),Z541⟩,⟨(R Z1336 u122 122),(R Z4974 u93 93),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2220 108),(R Z5525 u93 93),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3355,Z6822,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4478,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,(R Z5207 u127 127),Z1566,Z1566⟩,⟨Z2463,(R Z5626 u109 109),Z2463,Z2463⟩,⟨Z3570,(R Z6938 u80 80),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39464 ok39464)
