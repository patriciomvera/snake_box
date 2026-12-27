import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s39609 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 91268860657676) (lf 155653)) (node (lf 12953329817) (lf 864774699795087384) (lf 12953329817) (lf 12953329817)) (node (lf 58829979607107) (lf 105561572507706) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 1130507969470382092) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731907717) (lf 1008905281906409524) (lf 122056528871456) (lf 9731907717)) (node (lf 15570600072) (lf 94566456180780) (lf 15570600072) (lf 15570600072)) (node (lf 1531272257522401300) (lf 8412634137495366893632) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798647) (lf 1130512368456482842) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 112155286896651) (lf 130857453863016) (lf 14161191059)) (node (lf 3557187621) (lf 98964502691892) (lf 3557187621) (lf 3557187621)) (node (lf 9224371956933029675162) (lf 1117018059967332424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 1103486373719425066) (lf 3227925) (lf 3227925))) (node (node (lf 972861642219094152) (lf 1080990361923141643) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953567392) (lf 100060390441014) (lf 12953567392) (lf 12953567392)) (node (lf 9003074085041039229092) (lf 1117015861346893920) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375445) (lf 1103492972668338246) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138823) (lf 1035911484024225803) (lf 82473304375316) (lf 1138823)) (node (lf 15235063971) (lf 954846691000483864) (lf 15235063971) (lf 15235063971)) (node (lf 182524098150412) (lf 1080976068271767610) (lf 182524098150412) (lf 182524098150412)) (node (lf 132507192058031) (lf 1130493676355878932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017446539126980612) (lf 1008906381418037302) (lf 108862791794726) (lf 81000834017446539126980612)) (node (lf 3288703019) (lf 1035922479140896812) (lf 3288703019) (lf 3288703019)) (node (lf 14564253847) (lf 981890280339488832) (lf 14564253847) (lf 14564253847)) (node (lf 1121531563521933528) (lf 1130511269347491872) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147957909) (lf 1035940071326973963) (lf 12147957909) (lf 12147957909)) (node (lf 105015642742935) (lf 1026919677798449204) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701855) (lf 8412724216084984234060) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 134703328297008) (lf 3195173) (lf 3195173))) (node (node (lf 10403094669) (lf 774702703623634968) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 8412580088802280210486) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1117024657439916144) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 1103503968992739416) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409392645) (lf 918828887084204043) (lf 8560181044298291658772) (lf 1409392645)) (node (lf 12148121765) (lf 9150666008041444212760) (lf 12148121765) (lf 12148121765)) (node (lf 7449731147) (lf 1035951066443415610) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1130534358286712852) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 123154631229498) (lf 127554758180906) (lf 1187979)) (node (lf 3288719399) (lf 8855464070661142249516) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769429) (lf 105561572851776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 1103486373316771876) (lf 3219847) (lf 3219847))) (node (node (lf 100615582834835) (lf 1008926169741606923) (lf 100615582834835) (lf 100615582834835)) (node (lf 483381) (lf 954862084163272756) (lf 483381) (lf 483381)) (node (lf 193520556769312) (lf 1008922871877861460) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244337) (lf 16443293766) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 810731502924365848) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276964839618) (lf 918834387998048310) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454243941) (lf 16442785800) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457383) (lf 87970057289736) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 1116987273641295883) (lf 8191246163922941165590) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 819749694074175532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1745107) (lf 8456585274) (lf 1745107) (lf 1745107)) (node (lf 2056403) (lf 1130514567211335702) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 105562176553024) (lf 108864805060676) (lf 3288604689)) (node (lf 62126769446957) (lf 8486322028001467220020) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711884953) (lf 1008926169741606984) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 16845684774) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233365) (lf 1080987064931844192) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691372719) (lf 8486529193584326639668) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 1080980467258097748) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 1130514569895690302) (lf 3227975) (lf 3227975))) (node (node (lf 14966841503) (lf 1008889885857628184) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 8855473083357955145782) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 1103512759717183496) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391859) (lf 7969876220142187741192) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 83572212318232) (lf 8560054939110678544396) (lf 155659)) (node (lf 15101075617) (lf 1008889885857742872) (lf 15101075617) (lf 15101075617)) (node (lf 120410282221763) (lf 123151745351738) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929871) (lf 1103492968776024076) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1138699) (lf 98965107064884) (lf 8560054952304818077732) (lf 1138699)) (node (lf 32438747488291) (lf 8265006130714777223212) (lf 32438747488291) (lf 32438747488291)) (node (lf 119311307415701) (lf 918839885556187200) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 1130531060154433562) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 123154362794056) (lf 8781695118660283990078) (lf 14161240211)) (node (lf 134152566751396) (lf 8043645206227906461748) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832853205) (lf 1117019159478976584) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 1130514568553513002) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 126452293746699) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1080989262411546724) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 1130525565549002822) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 83571944439832) (lf 91269397528596) (lf 1204363)) (node (lf 12013887651) (lf 981868290106933272) (lf 12013887651) (lf 12013887651)) (node (lf 13758980237) (lf 1026937269984591930) (lf 13758980237) (lf 13758980237)) (node (lf 16108085422) (lf 134700106907668) (lf 16108085422) (lf 16108085422))) (node (node (lf 11610988677) (lf 105557411708935) (lf 127554489745446) (lf 11610988677)) (node (lf 3288703013) (lf 94566456295468) (lf 3288703013) (lf 3288703013)) (node (lf 14161600663) (lf 8855446067257749012544) (lf 14161600663) (lf 14161600663)) (node (lf 2056413) (lf 1130522264463933472) (lf 2056413) (lf 2056413))) (node (node (lf 117110136316053) (lf 112159515197516) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161190) (lf 1116991671688036404) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12913288357932668928030) (lf 8855464088253328293964) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227943) (lf 138002265882672) (lf 3227943) (lf 3227943))) (node (node (lf 14832378005) (lf 8412490000317058220056) (lf 14832378005) (lf 14832378005)) (node (lf 55531042054213) (lf 9150449851752004452406) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 1130485978969063432) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 1130534362850115672) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 981879282806915083) (lf 84672461881366) (lf 4630683653)) (node (lf 15369412773) (lf 7084360466799689891884) (lf 15369412773) (lf 15369412773)) (node (lf 16175079629) (lf 123153758814266) (lf 16175079629) (lf 16175079629)) (node (lf 679987) (lf 1130493676490096662) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 126450682773515) (lf 8781505956480817807402) (lf 1302667)) (node (lf 4228243499) (lf 9150620983040286703660) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865689) (lf 112157300195400) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 1103490771363348516) (lf 3293443) (lf 3293443))) (node (node (lf 12282175639) (lf 1035947770391609434) (lf 12282175639) (lf 12282175639)) (node (lf 434221) (lf 8265123228703135580212) (lf 434221) (lf 434221)) (node (lf 15101321377) (lf 1026937270387376212) (lf 15101321377) (lf 15101321377)) (node (lf 3359031) (lf 16443441240) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 819738698957897752) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243913) (lf 1103489669972656136) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457387) (lf 7969741112153366380552) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 98959939239947) (lf 104463939911706) (lf 581639)) (node (lf 15503581351) (lf 819749698637578284) (lf 15503581351) (lf 15503581351)) (node (lf 1794259) (lf 918839882200711232) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 1103509462121775126) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 954868683447631936) (lf 130855037943876) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 819754096684089396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1117015867454554264) (lf 1080983764853276744) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244301) (lf 1103490771497566246) (lf 3244301) (lf 3244301))) (node (node (lf 84122774184073) (lf 123154363039840) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550622) (lf 1026919679543509044) (lf 105565935550622) (lf 105565935550622)) (node (lf 55531981545509) (lf 1026940570264436826) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408201) (lf 1130531062570352702) (lf 3408201) (lf 3408201))) (node (node (lf 53328528744465) (lf 1080947480969297944) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259986953) (lf 100064014712886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465828) (lf 1130488178260787212) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408249) (lf 8191246156226359771144) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 981868290979348504) (lf 107761535320076) (lf 548883)) (node (lf 8265006124671624741008) (lf 1116976278525247512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 981896882577490058) (lf 131948912115770) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826572574767) (lf 1130525561656688652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 614411) (lf 1080962875944468532) (lf 118758262374436) (lf 614411)) (node (lf 90068884532267570048622602) (lf 8855301941074556616748) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9002984002601856041108) (lf 954868681233039424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693419988264484952) (lf 1130494776672829472) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10182836929063844724740) (lf 126450682888203) (lf 8191327254005001420868) (lf 10182836929063844724740)) (node (lf 1499191) (lf 864790091615698996) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 8456585288) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 1130525563669954602) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426501148682) (lf 9329164394) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161584323) (lf 1080963973643714614) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 1080989263351119972) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342681) (lf 1130534361642156102) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597587) (lf 819749699509993516) (lf 118757188632596) (lf 1597587)) (node (lf 10773132750418740527108) (lf 1026904285038542872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14832738501) (lf 116556688949306) (lf 14832738501) (lf 14832738501)) (node (lf 62129856913457) (lf 1130507970007253012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253969) (lf 9328721978) (lf 8560262118987189125158) (lf 253969)) (node (lf 130303739076749) (lf 9150503889449974857772) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568621060294) (lf 1026926275271098432) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 137455329968348) (lf 1130534359092019232) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 117110136283269) (lf 1026937272601968724) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8265060178308352278580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967070879) (lf 8855473095452583051340) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 138003608223792) (lf 3162411) (lf 3162411))) (node (node (lf 120957017735316) (lf 7084360455804573614104) (lf 120957017735316) (lf 120957017735316)) (node (lf 97926681115941660810297348) (lf 981884780365283382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1103472077786349576) (lf 135805189808295) (lf 135805189808295)) (node (lf 3514795) (lf 1130534363252768862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 1026915279751708683) (lf 7305658333195195957270) (lf 11074084997)) (node (lf 125905692565637) (lf 8043591158634331406380) (lf 125905692565637) (lf 125905692565637)) (node (lf 16107962572) (lf 1117018059967332410) (lf 16107962572) (lf 16107962572)) (node (lf 2007267) (lf 137998776008726) (lf 2007267) (lf 2007267))) (node (node (lf 1433759) (lf 9329000506) (lf 13153894448) (lf 1433759)) (node (lf 7449600047) (lf 1116987274044571692) (lf 7449600047) (lf 7449600047)) (node (lf 66526426767385) (lf 981901273039798344) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 1103500666968145956) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 1117012563684425818) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 9150566944242804670516) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 1035944469642133588) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244351) (lf 16443572328) (lf 3244351) (lf 3244351))) (node (node (lf 10805829783) (lf 8412535036313332006936) (lf 10805829783) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 1008906379203444790) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500738633) (lf 1103492968507588616) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309935) (lf 107761266884616) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1630343) (lf 98960878764043) (lf 7969903251635556663322) (lf 1630343)) (node (lf 15637733541) (lf 954857684640153644) (lf 15637733541) (lf 15637733541)) (node (lf 14698569875) (lf 1026926274868215872) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 1130493676758532122) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 1026926277485690944) (lf 127556637229126) (lf 1543675923)) (node (lf 3959873587) (lf 954862082686664756) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 1035951066443415624) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 1130522264866586662) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507017) (lf 1080989262411497483) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 1035926878798266420) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1080983764853407834) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195211) (lf 1130514570298343492) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516225552) (lf 7527136356769936703512) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57730333745161) (lf 954868679756480570) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630363545428901930) (lf 1130493675819008012) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506553) (lf 8560262102494514708488) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 1026904284635267079) (lf 122055186694156) (lf 1138821)) (node (lf 2886000675) (lf 9150503878454858579992) (lf 2886000675) (lf 2886000675)) (node (lf 182524098199620) (lf 981896874993221690) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826438324303) (lf 1130485979774369812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1663115) (lf 100064886734902) (lf 11140464678) (lf 1663115)) (node (lf 94569476931722) (lf 954857684640268332) (lf 94569476931722) (lf 94569476931722)) (node (lf 14564352151) (lf 8265123235300205346880) (lf 14564352151) (lf 14564352151)) (node (lf 136905775456473) (lf 16442982432) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108257235091) (lf 954875280517398604) (lf 8560289158177139441734) (lf 117108257235091)) (node (lf 11437512780695877238806) (lf 918833285130944564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810637) (lf 8265096220299510841420) (lf 1810637) (lf 1810637)) (node (lf 3178785) (lf 2007088) (lf 3178785) (lf 3178785))) (node (node (lf 14698111123) (lf 136348771008632) (lf 14698111123) (lf 14698111123)) (node (lf 15235342531) (lf 7527136373262611120182) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 9150666050922397696102) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473755) (lf 1130525565817438282) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 864785690750451723) (lf 8191237155624174780436) (lf 872488965)) (node (lf 15369281699) (lf 8855473066865280729112) (lf 15369281699) (lf 15369281699)) (node (lf 15906480269) (lf 1080983764853276730) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 1130514567077117972) (lf 16175194349) (lf 16175194349))) (node (node (lf 385055) (lf 116557561364538) (lf 104465013653546) (lf 385055)) (node (lf 1062944631225090188) (lf 981879283881033772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568620961942) (lf 1035933474525855808) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1720444884563509310) (lf 134701180649508) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256524826167014998022) (lf 1080980468130512980) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 9150503893848021368884) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818520) (lf 112158642618444) (lf 193520556818520) (lf 193520556818520)) (node (lf 3309867) (lf 138004682096688) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 8043591147639215128600) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1080963973643829302) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076843046387410583718) (lf 1103475376321282056) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457381) (lf 7305577260705321746440) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221601413) (lf 94565113888779) (lf 108861718052886) (lf 13221601413)) (node (lf 30239724199971) (lf 810742498040643628) (lf 30239724199971) (lf 30239724199971)) (node (lf 16107962512) (lf 1117019159478976570) (lf 16107962512) (lf 16107962512)) (node (lf 2023651) (lf 1103489670912180246) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 136348770959418) (lf 107764890763326) (lf 2214731789)) (node (lf 12819226791) (lf 7527091336166825705524) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 116555346772040) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 1130534359360454692) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 1035951068658057312) (lf 18143619768329) (lf 18143619768329)) (node (lf 96111964126363120197550110) (lf 1008905279691817012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 1080980466318524500) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 1103489673596534846) (lf 3195205) (lf 3195205))) (node (node (lf 12819095707) (lf 83567716024344) (lf 12819095707) (lf 12819095707)) (node (lf 12027736546106338197510) (lf 1026920777712959542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257893) (lf 1103503963624030216) (lf 15638257893) (lf 15638257893)) (node (lf 3457393) (lf 122054918258696) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760533807327459983364) (lf 954862082686615563) (lf 107762877497376) (lf 79791760533807327459983364)) (node (lf 15570616484) (lf 1035922479140782124) (lf 15570616484) (lf 15570616484)) (node (lf 1531272257522516036) (lf 1116998268757803072) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147495) (lf 16845586458) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 1080969471201902599) (lf 127556905664586) (lf 5570224147)) (node (lf 12282388643) (lf 1035926877187293236) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 123153758814280) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 1130534359494672422) (lf 3293455) (lf 3293455))) (node (node (lf 119307817394313) (lf 125352782102539) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362477601) (lf 9150666023434607001652) (lf 4362477601) (lf 4362477601)) (node (lf 130307766132933) (lf 9150612004428334268512) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375437) (lf 1103509465208782916) (lf 3375437) (lf 3375437))) (node (node (lf 15100813471) (lf 8486367048604578218008) (lf 15100813471) (lf 15100813471)) (node (lf 50033081294923) (lf 1035933474257109050) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 137998104920076) (lf 16175177933) (lf 16175177933)) (node (lf 3416479) (lf 82472767504396) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 7305658327697637818380) (lf 286725)) (node (lf 15100813465) (lf 918817891968155672) (lf 15100813465) (lf 15100813465)) (node (lf 99739700883462732043010058) (lf 112155286896698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1103489670241091596) (lf 1957999) (lf 1957999))) (node (node (lf 10268778629) (lf 1026919677798285323) (lf 127554087092256) (lf 10268778629)) (node (lf 1400875) (lf 864785691287486508) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 8486421113790339317824) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130791) (lf 1130514567479771162) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 116557292929096) (lf 8560172060188781084734) (lf 10403111059)) (node (lf 3557072917) (lf 864790089333997620) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029609626) (lf 125352782102600) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 1130507971483648042) (lf 3326229) (lf 3326229))) (node (node (lf 972865490711134344) (lf 1080990363735162982) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1581216) (lf 918834384642457654) (lf 1581216) (lf 1581216)) (node (lf 9003056068993060733092) (lf 8855473108646722584676) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391829) (lf 1130514570432561222) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 1080947482781679640) (lf 7969669061156398088212) (lf 1204359)) (node (lf 11476983971) (lf 8855392002071987912728) (lf 11476983971) (lf 11476983971)) (node (lf 13758980293) (lf 1117004865827602490) (lf 13758980293) (lf 13758980293)) (node (lf 16108085478) (lf 1103473178103300116) (lf 16108085478) (lf 16108085478))) (node (node (lf 11611021453) (lf 1026920777309929483) (lf 111061815083046) (lf 11611021453)) (node (lf 26941055131661) (lf 94565114118188) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577667223) (lf 8412724209487914467392) (lf 16577667223) (lf 16577667223)) (node (lf 136905574121688) (lf 1103490771094913056) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14295441557) (lf 112159515033676) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 1035926877187407924) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451407) (lf 1008918473831350348) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227941) (lf 138001863180336) (lf 3227941) (lf 3227941))) (node (node (lf 14832328853) (lf 7822194189957278826520) (lf 14832328853) (lf 14832328853)) (node (lf 46734143692867) (lf 8486367065097252634678) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805324288199) (lf 1103458883646619656) (lf 135805324288199) (lf 135805324288199)) (node (lf 3318163) (lf 1103509466550960216) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 954857684640038919) (lf 8191327227616722354196) (lf 2483134469)) (node (lf 11611185285) (lf 1116976278928293912) (lf 11611185285) (lf 11611185285)) (node (lf 6375989319) (lf 123152416636986) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 1130488178931875862) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 125351036928007) (lf 7231979454286396899370) (lf 1187975)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332377) (lf 1080969472141819968) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 1130507971080994852) (lf 3227907) (lf 3227907))) (node (node (lf 10268893331) (lf 1008926172627337306) (lf 10268893331) (lf 10268893331)) (node (lf 483373) (lf 8855392017465150701620) (lf 483373) (lf 483373)) (node (lf 15101321437) (lf 8855446078252865290324) (lf 15101321437) (lf 15101321437)) (node (lf 3260721) (lf 16845946950) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 8855247886883911794712) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 8265096208204882935862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 16845438984) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359083) (lf 7969714090555602108424) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 1116987274916986924) (lf 87971265249306) (lf 73735)) (node (lf 12282290339) (lf 7084369473998944649260) (lf 12282290339) (lf 12282290339)) (node (lf 14698586323) (lf 1117024657037197370) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 1103500666028621846) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 105557948629003) (lf 118760409858116) (lf 9731940489)) (node (lf 62125695672337) (lf 819754095341912116) (lf 62125695672337) (lf 62125695672337)) (node (lf 136904298930389) (lf 1026940568519524424) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 1130507971215212582) (lf 3326217) (lf 3326217))) (node (node (lf 48929945329673) (lf 1080987065200279648) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372703) (lf 1026919678201331764) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 1117009264277127252) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 1130522266477199422) (lf 3260743) (lf 3260743))) (node (node (lf 8191210140627843104918) (lf 1026904284635545624) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 9150620988537844842550) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145189) (lf 1130534357481406472) (lf 16175145189) (lf 16175145189)) (node (lf 3424627) (lf 8191237149027105013768) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 83571943997464) (lf 9395634188) (lf 286731)) (node (lf 106113677861009) (lf 1026904284635660312) (lf 106113677861009) (lf 106113677861009)) (node (lf 981896882577490058) (lf 125351037042746) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129856929839) (lf 1130514566540247052) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 106507) (lf 98963160465419) (lf 1044925280483147812) (lf 106507)) (node (lf 58827831861283) (lf 8412580083304722071596) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510330671253) (lf 8265096213702441074752) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1130534358689366042) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 123154631229512) (lf 7969885260326791331908) (lf 7748434236364146507923)) (node (lf 134152566751380) (lf 8265006135112823734324) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832853197) (lf 126452293746760) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 1103500667370799146) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 131948912394247) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 1026920777309962294) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 1117018059967381604) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178841) (lf 1103509465343000646) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335435) (lf 83572212875288) (lf 104463537258516) (lf 1335435)) (node (lf 15235113123) (lf 8412724187497681911832) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 116555346772026) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957436235950) (lf 137998641790996) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552835717) (lf 105557411708939) (lf 130853024677926) (lf 112711552835717)) (node (lf 26941055082509) (lf 8412634126500250615852) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907031) (lf 9150593972437638709312) (lf 14966907031) (lf 14966907031)) (node (lf 2007277) (lf 1130525562998865952) (lf 2007277) (lf 2007277))) (node (node (lf 12147925125) (lf 981901276328181844) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220161174) (lf 98964502806580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12913288357382577569822) (lf 9150611993433217990732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260711) (lf 134704670638128) (lf 3260711) (lf 3260711))) (node (node (lf 14832377997) (lf 9150359763266782461976) (lf 14832377997) (lf 14832377997)) (node (lf 55531042086981) (lf 864791192469504054) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1130488177992351752) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 1103509466953613406) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 981879286095626284) (lf 87970996813846) (lf 4630814725)) (node (lf 15369281669) (lf 810742495758942252) (lf 15369281669) (lf 15369281669)) (node (lf 15101173905) (lf 1035953265466703930) (lf 15101173905) (lf 15101173905)) (node (lf 1666396739890462770) (lf 1130494776001740822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433739) (lf 126453166161978) (lf 7453367404769078444074) (lf 1433739)) (node (lf 7449468971) (lf 1035922480751755308) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769417) (lf 1080976068271767624) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 1130512369127571492) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 119853881704455) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 15101305049) (lf 8855464092651374805076) (lf 15101305049) (lf 15101305049)) (node (lf 3424567) (lf 16846094424) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 7084369463003828371480) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 9150539923744552026166) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66527500755017) (lf 1130511267736879112) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506539) (lf 93467615510536) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122439) (lf 98965375107124) (lf 111061009776666) (lf 1122439)) (node (lf 15503646887) (lf 864785690750566444) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 954868679756546112) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 1130531059885998102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1187977) (lf 1008911878976176192) (lf 111063962566726) (lf 1187977)) (node (lf 91882494649641645491191824) (lf 864790088797077556) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794139) (lf 1117012562409111624) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 1130512369261789222) (lf 3260685) (lf 3260685))) (node (node (lf 119307280507029) (lf 1035953267681312868) (lf 119307280507029) (lf 119307280507029)) (node (lf 105565935485086) (lf 1035926877456089140) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139018789) (lf 1035947768177016922) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424585) (lf 1130534361105285182) (lf 3424585) (lf 3424585))) (node (node (lf 53330676293657) (lf 1116976278525132824) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333745221) (lf 1116992771602710582) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 1103469879031496716) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 8560181037701221892104) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 108861046964236) (lf 548899)) (node (lf 1335331) (lf 83571340017688) (lf 1335331) (lf 1335331)) (node (lf 119860392116362) (lf 136347495497786) (lf 119860392116362) (lf 119860392116362)) (node (lf 69826438324327) (lf 1103509461450686476) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155211) (lf 1116991671687872523) (lf 127554355527716) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 9150449846254446313516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002017000365523092) (lf 8855392024062220468288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 1130496975696117792) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182981044251920580612) (lf 126453166161992) (lf 8560262135479863541828) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 8855301945472603127860) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843421) (lf 1117024657037197384) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 1103509463463952426) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 1117024658312331376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 1116992771199549494) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 1117018060370149476) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359067) (lf 1103500669518282826) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 94561892663303) (lf 127553281785876) (lf 1597603)) (node (lf 10773348923200854310916) (lf 8855464059666025971736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906480325) (lf 1026940568519524410) (lf 15906480325) (lf 15906480325)) (node (lf 202317723713640) (lf 1103489670777962516) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 385041) (lf 112155286781963) (lf 8781623047872106397734) (lf 385041)) (node (lf 95119165653132) (lf 8265096202707324796972) (lf 95119165653132) (lf 95119165653132)) (node (lf 999917878626533526) (lf 8855464081656258527296) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 69826438225983) (lf 1103473179177041956) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230218758660702340) (lf 1035944471588290644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341803) (lf 8412634130898297126964) (lf 4228341803) (lf 4228341803)) (node (lf 123160269373598) (lf 1035940072937799756) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195179) (lf 134705744511024) (lf 3195179) (lf 3195179))) (node (node (lf 120957017735308) (lf 810731500642664472) (lf 120957017735308) (lf 120957017735308)) (node (lf 117111747289283) (lf 1008906378532159542) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394310) (lf 1130493675550572552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375461) (lf 1103512766159634536) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221568645) (lf 1026915282369413164) (lf 7453250300183650320406) (lf 13221568645)) (node (lf 125906229436549) (lf 8264952087519248678956) (lf 125906229436549) (lf 125906229436549)) (node (lf 15034056848) (lf 125352782102586) (lf 15034056848) (lf 15034056848)) (node (lf 2007251) (lf 16442900502) (lf 2007251) (lf 2007251))) (node (node (lf 783713206245867654) (lf 131948912001035) (lf 14496235568) (lf 783713206245867654)) (node (lf 11745452199) (lf 819754092120686644) (lf 11745452199) (lf 11745452199)) (node (lf 12691792317210304249880) (lf 1008922871206674504) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 1103503965503078436) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768341) (lf 119856096591962) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 981883683269722164) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 8855473099850629562452) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 16846225512) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 9150404799263056248856) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 1130514566271811592) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375473) (lf 108860778528776) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 98965375221812) (lf 91270202834976) (lf 1122313)) (node (lf 15637733513) (lf 981879282807029804) (lf 15637733513) (lf 15637733513)) (node (lf 1744981) (lf 1035933474257174592) (lf 1744981) (lf 1744981)) (node (lf 2007221) (lf 1130494776270176282) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 105560230330375) (lf 130855172161606) (lf 1812111379)) (node (lf 12282405043) (lf 981883680853540916) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275482) (lf 123152416637000) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 1103503965637296166) (lf 3211535) (lf 3211535))) (node (node (lf 88520954912905) (lf 1080989264223535204) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592305) (lf 1080962874132480052) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727093284) (lf 1117012562409242714) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3244363) (lf 1103500669115629636) (lf 3244363) (lf 3244363))) (node (node (lf 87046201075363972919787536) (lf 7822284261949826400280) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12101532535098123534404) (lf 981890277923356730) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1630361895557480490) (lf 1130494775330652172) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539321) (lf 8781623031379431981064) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 1026904286984699928) (lf 127552744914956) (lf 1204357)) (node (lf 11208532131) (lf 8265096191712208519192) (lf 11208532131) (lf 11208532131)) (node (lf 1495237412451287052) (lf 1008918473160097850) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110620845065368920025317422) (lf 1130488178797658132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 864791188308672523) (lf 1071947978161651750) (lf 1155085)) (node (lf 95668988559498) (lf 981879282807144492) (lf 95668988559498) (lf 95668988559498)) (node (lf 14967054535) (lf 8412697187890150195264) (lf 14967054535) (lf 14967054535)) (node (lf 1121531563521933528) (lf 16845635616) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147925139) (lf 981896878281670732) (lf 8781695132953935151192) (lf 12147925139)) (node (lf 105015642841255) (lf 954862082686779444) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 954875278302806092) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 2056240) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 6641602569237720039448) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1117019159881777254) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490139) (lf 1103509465611436106) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 864785695783780396) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 99517413499043) (lf 9150620972045170425880) (lf 99517413499043) (lf 99517413499043)) (node (lf 8707854107422429315212) (lf 1117012562409111610) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194345) (lf 1130525562193559572) (lf 16175194345) (lf 16175194345))) (node (node (lf 647199) (lf 119855827861562) (lf 107763548586026) (lf 647199)) (node (lf 129753983254668) (lf 981879285223211052) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568218308758) (lf 8855473088855513284672) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1720444884026638398) (lf 137999715532836) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10256632912558071889926) (lf 1117009264881107028) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 32439015923739) (lf 918833288486420532) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315872) (lf 981901274113589332) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326251) (lf 16443228222) (lf 3326251) (lf 3326251))) (node (node (lf 2214846491) (lf 8264952076524132401176) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 1116992771199664182) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 1130496974085505032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506533) (lf 7969660047360073564168) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074183301) (lf 94567328989228) (lf 118757322850326) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 8855247897879028072492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1728595) (lf 126452293746746) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1130511268676403222) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 8456192011) (lf 108864402407486) (lf 3288473613)) (node (lf 16040452263) (lf 8043600170231632674868) (lf 16040452263) (lf 16040452263)) (node (lf 14564368537) (lf 1080980466318344264) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 1130496976098770982) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233367) (lf 1035951066443415563) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251527134608856825886) (lf 8855446060660679245876) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 1117009263874359380) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 1130511271360757822) (lf 3342661) (lf 3342661))) (node (node (lf 14966579355) (lf 918817891968040984) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 8855464076158700388406) (lf 15503777987) (lf 15503777987)) (node (lf 136905372803303) (lf 1130525561388253192) (lf 136905372803303) (lf 136905372803303)) (node (lf 3482023) (lf 127552476479496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 954862086377865268) (lf 108862389141536) (lf 9740205138888510980100)) (node (lf 127554490237064) (lf 94565114003500) (lf 127554490237064) (lf 127554490237064)) (node (lf 1531272257522515988) (lf 105561572573248) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 1130507970409906202) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1080969473014235200) (lf 122060286967896) (lf 10134659219)) (node (lf 12282388627) (lf 98963160514612) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 1035953265466703944) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 138000118186026) (lf 3326223) (lf 3326223))) (node (node (lf 720660063086346376) (lf 125353654730852) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953567392) (lf 1080962875072053300) (lf 12953567392) (lf 12953567392)) (node (lf 128108474179749) (lf 1026943868799320160) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 1130531062973005892) (lf 3391821) (lf 3391821))) (node (node (lf 106113677910169) (lf 864774698452910104) (lf 106113677910169) (lf 106113677910169)) (node (lf 58829174317131) (lf 105560230330426) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 16442818572) (lf 16175177901) (lf 16175177901)) (node (lf 3359103) (lf 87970325725196) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 83571943604235) (lf 7453232280287582666764) (lf 548869)) (node (lf 12953329809) (lf 954846689523990552) (lf 12953329809) (lf 12953329809)) (node (lf 99740291179273090748661770) (lf 116553870278714) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 1103490769752735756) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10268844169) (lf 1026919680415924276) (lf 91270471270436) (lf 10268844169)) (node (lf 58827026571307) (lf 7527136367765052981292) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510599237829) (lf 918839884214009920) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040055) (lf 1130522264061280282) (lf 2040055) (lf 2040055))) (node (node (lf 12013723795) (lf 116557561364552) (lf 8781532989073698357310) (lf 12013723795)) (node (lf 1387137825643986964) (lf 7527136372163099492404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224362949183415074970) (lf 126450951569480) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 1130511270018580522) (lf 3162391) (lf 3162391))) (node (node (lf 972865490711117960) (lf 1117019160485757030) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1597507) (lf 954863182198292534) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 9150621013826612281444) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 1103500669249847366) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 1116976279532273688) (lf 87970862596116) (lf 1335431)) (node (lf 12013854883) (lf 9150539907251877609496) (lf 12013854883) (lf 12013854883)) (node (lf 14832738507) (lf 112158642372666) (lf 14832738507) (lf 14832738507)) (node (lf 131957436235950) (lf 1130494775867523092) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 13758505101) (lf 1116992772475125814) (lf 118758396592166) (lf 13758505101)) (node (lf 3020251173) (lf 1080958476085690412) (lf 3020251173) (lf 3020251173)) (node (lf 14967005383) (lf 8486511185782886891584) (lf 14967005383) (lf 14967005383)) (node (lf 2056411) (lf 1130512368859136032) (lf 2056411) (lf 2056411))) (node (node (lf 99516071190661) (lf 1080976068271767563) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505322647) (lf 98963160629300) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451359) (lf 9150593979034708475980) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 134703462531120) (lf 3162407) (lf 3162407))) (node (node (lf 14832328845) (lf 8043555118842196099096) (lf 14832328845) (lf 14832328845)) (node (lf 46734412161093) (lf 864791191127326774) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608413863) (lf 1130480481410842632) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342687) (lf 1130531064315183192) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630618117) (lf 954857684640038923) (lf 8560262109091584475156) (lf 4630618117)) (node (lf 15369347237) (lf 6715425585324827770924) (lf 15369347237) (lf 15369347237)) (node (lf 7449731143) (lf 1080987063388209210) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1130491477466808342) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 125351036928011) (lf 7453340383171314171946) (lf 1302673)) (node (lf 7449485359) (lf 1035922479409578028) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 1116998269160849472) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 1103489671851704356) (lf 3252619) (lf 3252619))) (node (node (lf 100615985504407) (lf 1026940571136852058) (lf 100615985504407) (lf 100615985504407)) (node (lf 532533) (lf 9150539922645040398388) (lf 532533) (lf 532533)) (node (lf 15101321433) (lf 9150593983432754987092) (lf 15101321433) (lf 15101321433)) (node (lf 3309873) (lf 16443326538) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 9150395792063801491480) (lf 4228112411) (lf 4228112411)) (node (lf 1026932878448541828) (lf 8486457137089800208438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 1103486371437723656) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391851) (lf 90169080578056) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 94567329153068) (lf 91269800181786) (lf 188423)) (node (lf 15503515811) (lf 819749695013699628) (lf 15503515811) (lf 15503515811)) (node (lf 14295916739) (lf 131949851967546) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 1130522263792844822) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 105562444988480) (lf 122058944790596) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 8855256909476329340980) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493337) (lf 1035947767908483144) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178765) (lf 1103489671985922086) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 1117015861950873696) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144030826654) (lf 8855464075059188760628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1035953273856082082) (lf 1008926170412744794) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293511) (lf 1130525565012131902) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 1035911484024504344) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 1035927978309894198) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016101) (lf 1103464381473275916) (lf 16712016101) (lf 16712016101)) (node (lf 3252619) (lf 8560172030501967134728) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 83572212432920) (lf 1044912086343614476) (lf 548875)) (node (lf 123708011454617) (lf 83569997840408) (lf 123708011454617) (lf 123708011454617)) (node (lf 112163810721930) (lf 126450682888250) (lf 112163810721930) (lf 112163810721930)) (node (lf 69826572574823) (lf 1103500665357533196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 221195) (lf 98965375500340) (lf 107763145932836) (lf 221195)) (node (lf 90067113590792198824411146) (lf 8486367059599694495788) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9003002018649834406084) (lf 8412670166292385923136) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023607) (lf 1103472079396962336) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 125353654517832) (lf 8191246189211708604484) (lf 1220629)) (node (lf 1098977826827436180) (lf 8412580087702768582708) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810651) (lf 131948912394312) (lf 1810651) (lf 1810651)) (node (lf 3293463) (lf 1130522265135022122) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845061103626) (lf 136348770959466) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13356277955) (lf 1035927976698921014) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616103) (lf 125352782151780) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227993) (lf 1130531063107223622) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597579) (lf 810742494416699403) (lf 107762072190996) (lf 1597579)) (node (lf 1351717) (lf 8486511163792654336024) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 1080980466318344250) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040902830) (lf 16442884116) (lf 16040902830) (lf 16040902830))) (node (node (lf 13758734477) (lf 105562444922938) (lf 7305793449980110340134) (lf 13758734477)) (node (lf 3288702989) (lf 8486421102795223040044) (lf 3288702989) (lf 3288702989)) (node (lf 16577716375) (lf 1008911878103760960) (lf 16577716375) (lf 16577716375)) (node (lf 2007261) (lf 1103509462792863776) (lf 2007261) (lf 2007261))) (node (node (lf 14295408773) (lf 1008922873824018516) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 7822338320538517733428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321435) (lf 1026932873683042380) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 138003205521456) (lf 3309863) (lf 3309863))) (node (node (lf 14832279693) (lf 6715425574329711493144) (lf 14832279693) (lf 14832279693)) (node (lf 97926090784102505085681668) (lf 918834384642572342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941351) (lf 1103469878763061256) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473761) (lf 1130531064717836382) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9463472261) (lf 1008900880973791243) (lf 7969714098252183502870) (lf 9463472261)) (node (lf 99517413499013) (lf 7527082324569524437036) (lf 99517413499013) (lf 99517413499013)) (node (lf 16174915729) (lf 125351439925306) (lf 16174915729) (lf 16174915729)) (node (lf 2023669) (lf 1130496975025029142) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 7114014727) (lf 7969903260431649685546) (lf 1302663)) (node (lf 4228243495) (lf 94566456573996) (lf 4228243495) (lf 4228243495)) (node (lf 53332287234073) (lf 1117004865827602504) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 1103492970386636836) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 119856096428122) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 981883681927544884) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304993) (lf 9150611997831264501844) (lf 15101304993) (lf 15101304993)) (node (lf 3522871) (lf 16443490398) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 819738699897421848) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 981884782781349942) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1103490769484300296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244399) (lf 9127198728) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 864790088797028363) (lf 118757591285786) (lf 1237127)) (node (lf 8486322024707295297670) (lf 94562832302124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728659) (lf 981890277923422272) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 1130534358420930582) (lf 2040053) (lf 2040053))) (node (node (lf 1319057) (lf 1026926274868150279) (lf 118760544075846) (lf 1319057)) (node (lf 11216124835161333678096) (lf 98960878813236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232909840411) (lf 119855223881800) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 1130514568285077542) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929289) (lf 1035953265466703883) (lf 88520954929289) (lf 88520954929289)) (node (lf 864796144030826654) (lf 8855473082258443518004) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603338648727339076) (lf 8855473103149164445786) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3457353) (lf 1103490773510832196) (lf 3457353) (lf 3457353))) (node (node (lf 10625612834976808763408) (lf 83571339903000) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166948361) (lf 105557948629050) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 1130491476795719692) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 7969903241739952013320) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857349643) (lf 111060070252556) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 7822338305145354944536) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 8456306746) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 1130531059214909452) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1269899) (lf 1116991672963498036) (lf 93469628776486) (lf 1269899)) (node (lf 783720904639398026) (lf 864785694911365164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834291348) (lf 9150539929242110165056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307161176) (lf 134700912214048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268876947) (lf 131950724382792) (lf 8191327255104513048646) (lf 10268876947)) (node (lf 11437512784544503578662) (lf 9150449850652492824628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 131949851967560) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 1130531061228175402) (lf 3244315) (lf 3244315))) (node (node (lf 10671579283) (lf 131949851967499) (lf 10671579283) (lf 10671579283)) (node (lf 13624729795) (lf 100064014319670) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780391) (lf 1080990361923174502) (lf 65428391780391) (lf 65428391780391)) (node (lf 3391835) (lf 1130522267282505802) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 94561892663307) (lf 7305793440084505690132) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 9150611964845915668504) (lf 11611185315) (lf 11611185315)) (node (lf 13758931085) (lf 1035947767908483130) (lf 13758931085) (lf 13758931085)) (node (lf 1657386792662138928) (lf 1103490770289606676) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 647185) (lf 112159514787898) (lf 11408900138) (lf 647185)) (node (lf 129753983303844) (lf 9150539918246993887276) (lf 129753983303844) (lf 129753983303844)) (node (lf 1108007568621060246) (lf 9150611986836148224064) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1720444884563640414) (lf 1130494776941264932) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1237015) (lf 1035944469373550603) (lf 1237015) (lf 1237015)) (node (lf 4228341787) (lf 8486421107193269551156) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 1080976068272013388) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 138004279394352) (lf 3244331) (lf 3244331))) (node (node (lf 120956615032972) (lf 7527082313574408159256) (lf 120956615032972) (lf 120956615032972)) (node (lf 125907840311491) (lf 1026920777310076982) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 1103473177297993736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 76974940848136) (lf 3391845) (lf 3391845)))) (node (node (node (lf 10000375941) (lf 1035922479140667403) (lf 104463671476246) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8412526040109193527340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16107798672) (lf 126450951569466) (lf 16107798672) (lf 16107798672)) (node (lf 2007219) (lf 16845553686) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 131950724382778) (lf 15570108464) (lf 1187857)) (node (lf 12819226795) (lf 7084369478396991160372) (lf 12819226795) (lf 12819226795)) (node (lf 12691900403601361141784) (lf 1026937269984591944) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3547567) (lf 1130525563267301412) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 1026943869403299936) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148527) (lf 8412724202890844700724) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040483) (lf 9150621005030519259220) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 16443621486) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 819738703521300504) (lf 14966595743) (lf 14966595743)) (node (lf 12027736542807803314182) (lf 1008906380545622070) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789404901) (lf 1103500665089097736) (lf 132506789404901) (lf 132506789404901)) (node (lf 3408241) (lf 111059801817096) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40133852274697) (lf 918833285130780683) (lf 10737811488) (lf 40133852274697)) (node (lf 15637717129) (lf 1008900880973905964) (lf 15637717129) (lf 15637717129)) (node (lf 48933972369429) (lf 105560230395968) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023543) (lf 1130496975293464602) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 105560230330379) (lf 118760812511306) (lf 1812127763)) (node (lf 12148170915) (lf 1008905279020417076) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224209946) (lf 1080987063388209224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 1130525563401519142) (lf 3244303) (lf 3244303))) (node (node (lf 119307817394325) (lf 1117018060974129252) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362592289) (lf 1116991671688314932) (lf 4362592289) (lf 4362592289)) (node (lf 128108474425541) (lf 119855224012890) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293515) (lf 1130522266879852612) (lf 3293515) (lf 3293515))) (node (node (lf 10805829785) (lf 8043645190834743672856) (lf 10805829785) (lf 10805829785)) (node (lf 12101532535098123517960) (lf 1008911876090232890) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13355938164155175485482) (lf 1130496974353940492) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3187075) (lf 8560289124092278980616) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 1026904287253135384) (lf 130851279847436) (lf 1335429)) (node (lf 11476967587) (lf 8412670144302153367576) (lf 11476967587) (lf 11476967587)) (node (lf 182524098199564) (lf 1035940071326974010) (lf 182524098199564) (lf 182524098199564)) (node (lf 110621361578709332299202606) (lf 1130491477332590612) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 9887652990688889487364) (lf 100064886849590) (lf 104464745218086) (lf 9887652990688889487364)) (node (lf 1417261) (lf 1008900880974020652) (lf 1417261) (lf 1417261)) (node (lf 14967054487) (lf 981890278997311552) (lf 14967054487) (lf 14967054487)) (node (lf 136905708437736) (lf 1130507970812559392) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295408787) (lf 1008918476045942860) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 981883680853655604) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034767) (lf 9150539935839179931724) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 134702925594672) (lf 3244321) (lf 3244321))) (node (node (lf 10805797013) (lf 774702702684110872) (lf 10805797013) (lf 10805797013)) (node (lf 15235375299) (lf 8043645207327418089526) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1117024657037197418) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211615) (lf 1130531063375659082) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 94562832187403) (lf 7969885233938512265236) (lf 2483101701)) (node (lf 125905692565667) (lf 1035911485635477528) (lf 125905692565667) (lf 125905692565667)) (node (lf 5302214727) (lf 119855223881786) (lf 5302214727) (lf 5302214727)) (node (lf 16175177961) (lf 1103509461987557396) (lf 16175177961) (lf 16175177961))) (node (node (lf 647215) (lf 119852807700491) (lf 108863060230186) (lf 647215)) (node (lf 1433647) (lf 9150593961442522431532) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1035933475868033088) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 16443015204) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923078) (lf 1117009265149542484) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11584834533905444192282) (lf 8265096207105371308084) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 193520556818464) (lf 981901275455766612) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178801) (lf 16845881406) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 8412526029114077249560) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311429) (lf 100064014434358) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 134699301601288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 82472499068936) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 1080958476085461003) (lf 122055857782806) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 9150395803058917769260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 131948912394298) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1103490770423824406) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 9329164346) (lf 118760007204926) (lf 2214731785)) (node (lf 16040583343) (lf 8264961099116549947444) (lf 16040583343) (lf 16040583343)) (node (lf 16711950553) (lf 1117009263874179144) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 137999849750566) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346057) (lf 123154362876000) (lf 48929945346057) (lf 48929945346057)) (node (lf 96114251527134608588390430) (lf 9150593965840568942644) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 116556689129556) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 1103490773108179006) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 954846689523875864) (lf 12819095703) (lf 12819095703)) (node (lf 126457193447558) (lf 1026920779055136822) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175145191) (lf 1103509461182251016) (lf 16175145191) (lf 16175145191)) (node (lf 3506545) (lf 130851011411976) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9740205143286557491204) (lf 981883680853491723) (lf 111061412429856) (lf 9740205143286557491204)) (node (lf 127554490237064) (lf 1080958476085575724) (lf 127554490237064) (lf 127554490237064)) (node (lf 12544182333624451366932) (lf 7822338327135587500096) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 1103489671180615706) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1116998270033264704) (lf 127557845188696) (lf 10403094675)) (node (lf 819754100241744018) (lf 1080962874132086836) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610245001371) (lf 125351439925320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 16443064362) (lf 3178773) (lf 3178773))) (node (node (lf 7969714099905612644488) (lf 126450951569415) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581246) (lf 1116991672091082804) (lf 1581246) (lf 1581246)) (node (lf 130307497435301) (lf 1117015860944126048) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 1103512763743715396) (lf 3457357) (lf 3457357))) (node (node (lf 123705863954585) (lf 8855301930079440338968) (lf 123705863954585) (lf 123705863954585)) (node (lf 58829979623499) (lf 1080969471201902650) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676941) (lf 16845471756) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 90169349013516) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 83566776221707) (lf 93467883945996) (lf 286727)) (node (lf 15100813457) (lf 981868287690866712) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 119852807815226) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574827) (lf 1130512367516958732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 684626317392527492) (lf 1035926877187244043) (lf 93469494558756) (lf 684626317392527492)) (node (lf 58827831877675) (lf 7822284272944942678060) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237781) (lf 8855355995265201438784) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 1130525562596212762) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 119852807815179) (lf 8560199081786545356862) (lf 12013756563)) (node (lf 99517816152213) (lf 7822284277342989189172) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101305051) (lf 1080990361923141704) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 1130512369530224682) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1117019159478976523) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 981884780365168694) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041038983332) (lf 1035953267077333092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473749) (lf 1103503967784779846) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 1116976279800709144) (lf 7969714097152671875092) (lf 1597575)) (node (lf 15235080355) (lf 954846692342661144) (lf 15235080355) (lf 15235080355)) (node (lf 15906480331) (lf 1008922871206674490) (lf 15906480331) (lf 15906480331)) (node (lf 131957436235950) (lf 1130496974890811412) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552868493) (lf 100064014286859) (lf 122056931524646) (lf 112711552868493)) (node (lf 24741897609229) (lf 1116987273641525292) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005335) (lf 1008911876761583680) (lf 14967005335) (lf 14967005335)) (node (lf 2056429) (lf 1130514567882424352) (lf 2056429) (lf 2056429))) (node (node (lf 117108257235077) (lf 1117004867103031372) (lf 117108257235077) (lf 117108257235077)) (node (lf 855784546461073558) (lf 1080962874132201524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12913153249393756454942) (lf 8486529206778466173004) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 138001997414448) (lf 3211559) (lf 3211559))) (node (node (lf 10805747853) (lf 8264916047727113371672) (lf 10805747853) (lf 10805747853)) (node (lf 55530505183301) (lf 8855301946572114755638) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 1130484879457419272) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375457) (lf 1103512765085892696) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 954857688331354156) (lf 8560289130689348747284) (lf 2483200005)) (node (lf 12148056197) (lf 810742494819418156) (lf 12148056197) (lf 12148056197)) (node (lf 7449862223) (lf 1117015860944044090) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 1103472078725873686) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 125353654517818) (lf 8560145027595900534826) (lf 1433745)) (node (lf 3154468903) (lf 8855473077860397006892) (lf 3154468903) (lf 3154468903)) (node (lf 48933972287513) (lf 981896874993221704) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 1130511269615927332) (lf 3260675) (lf 3260675))) (node (node (lf 10671562903) (lf 1035947767908483083) (lf 10671562903) (lf 10671562903)) (node (lf 532525) (lf 954862085505450036) (lf 532525) (lf 532525)) (node (lf 123710025179297) (lf 1008922873220038740) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391797) (lf 16845979722) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 810731504266543128) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276495052932) (lf 954863183674900534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 1130507969201946632) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 91268592222216) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 819754091852234763) (lf 93468823470106) (lf 319495)) (node (lf 12282355879) (lf 819749697295401004) (lf 12282355879) (lf 12282355879)) (node (lf 14295916691) (lf 136347898544186) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 1130525562327777302) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 954868679756480519) (lf 127556503011396) (lf 1187981)) (node (lf 11216124835161333678124) (lf 9150404814656219037748) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136904298930329) (lf 119853881704520) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195149) (lf 1130511269750145062) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929301) (lf 1117015860944044043) (lf 88520954929301) (lf 88520954929301)) (node (lf 105565935550638) (lf 9150611980239078457396) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1026940568922259546) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 1103509464806129726) (lf 3342663) (lf 3342663))) (node (node (lf 35736342749209) (lf 83569997725720) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166964745) (lf 1080963973644107830) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712081641) (lf 1130485979237498892) (lf 16712081641) (lf 16712081641)) (node (lf 3375481) (lf 7969885227341442498568) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 954846692946640920) (lf 104463000387596) (lf 286739)) (node (lf 123708011454609) (lf 1080947480969412632) (lf 123708011454609) (lf 123708011454609)) (node (lf 119860459298954) (lf 7114129466) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826572574799) (lf 1103503963892465676) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 352267) (lf 1080962874132037643) (lf 108862657576996) (lf 352267)) (node (lf 90068884478223274941366282) (lf 864785693569187884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002018649834406036) (lf 8486457142587358347328) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 1130493677161185312) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 126452897726536) (lf 8560181070686570725444) (lf 46732801155093)) (node (lf 134152566636692) (lf 8486367063997741006900) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305045) (lf 136347495776328) (lf 15101305045) (lf 15101305045)) (node (lf 3326231) (lf 1103503965905731626) (lf 3326231) (lf 3326231))) (node (node (lf 10404368998033136959498) (lf 8456585227) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624713411) (lf 100062672142390) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 9150666049822886068324) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277145) (lf 1103512763877933126) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1335443) (lf 810742500255236140) (lf 108861583835156) (lf 1335443)) (node (lf 55528894341157) (lf 9150593950447406153752) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871693) (lf 1117009263874179130) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 16845537300) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 9060286522) (lf 8560181054193896308774) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577519767) (lf 8486529200181396406336) (lf 16577519767) (lf 16577519767)) (node (lf 1941725) (lf 1130531060557086752) (lf 1941725) (lf 1941725))) (node (node (lf 14295670933) (lf 1008922874092453972) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220062870) (lf 8043699249423435006004) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101321375) (lf 1035940071595622476) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 134705073340464) (lf 3326247) (lf 3326247))) (node (node (lf 87971266199692) (lf 810731499703140376) (lf 87971266199692) (lf 87971266199692)) (node (lf 97926681079912863791333380) (lf 954863182198407222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1130491476527284232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490145) (lf 1103512765488545886) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 1008900883859898412) (lf 91269531746326) (lf 10000343173)) (node (lf 125906229502117) (lf 7822230229749414133804) (lf 125906229502117) (lf 125906229502117)) (node (lf 16175079569) (lf 1080989262411497530) (lf 16175079569) (lf 16175079569)) (node (lf 2056437) (lf 134700241125398) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 7114014731) (lf 8560199070791429079082) (lf 1433735)) (node (lf 7449468967) (lf 9150666019036560490540) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769369) (lf 112158642372680) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 1130514568150859812) (lf 3449251) (lf 3449251))) (node (node (lf 6715326495144419672198) (lf 1080983766665396314) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356244527) (lf 8855419039062914973748) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272225) (lf 1026937271729553492) (lf 15101272225) (lf 15101272225)) (node (lf 3391803) (lf 16846143582) (lf 3391803) (lf 3391803))) (node (node (lf 10805829787) (lf 7822239225953552613400) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 8412724203990356328502) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227529) (lf 1130512367248523272) (lf 62129454227529) (lf 62129454227529)) (node (lf 3285391) (lf 104462731952136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 98965106786356) (lf 122056126218266) (lf 1368199)) (node (lf 11208532105) (lf 918828887084318764) (lf 11208532105) (lf 11208532105)) (node (lf 14698569923) (lf 1008911876090298432) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 1130491477735243802) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1026926274868150283) (lf 122059079008326) (lf 1204243)) (node (lf 3691421747) (lf 918833285130829876) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 1026943867054456904) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 1103500667102363686) (lf 3326221) (lf 3326221))) (node (node (lf 119307817394327) (lf 1035953267949748324) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015575691422) (lf 9150620987438333214772) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603338648727339044) (lf 1035947769519194202) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3162443) (lf 1130512371275055172) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884619280) (lf 864774696171208728) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259970569) (lf 918839882200645690) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098538) (lf 1103472078054785036) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 8191327221019652587528) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 1008889888743620632) (lf 118756651761676) (lf 1106053)) (node (lf 2885984291) (lf 8412634115505134338072) (lf 2885984291) (lf 2885984291)) (node (lf 42336231399437) (lf 954875276826345530) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 1130534357749841932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1400971) (lf 98964502642699) (lf 7453250308979743342630) (lf 1400971)) (node (lf 95669055742090) (lf 918828887084433452) (lf 95669055742090) (lf 95669055742090)) (node (lf 14564352199) (lf 954868682575216704) (lf 14564352199) (lf 14564352199)) (node (lf 206716307046488) (lf 137999447097376) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 99516071190675) (lf 136348502523976) (lf 8560262136579375169606) (lf 99516071190675)) (node (lf 11437512784544503578646) (lf 864790092957876276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810645) (lf 136347898544200) (lf 1810645) (lf 1810645)) (node (lf 3326235) (lf 1130534359763107882) (lf 3326235) (lf 3326235))) (node (node (lf 14698143899) (lf 131950724497520) (lf 14698143899) (lf 14698143899)) (node (lf 14161600707) (lf 864791188845625398) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1117019159479009382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 1103503968053215306) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 94567328596012) (lf 7969876226739257507860) (lf 1089541)) (node (lf 12148056227) (lf 1026904286380720152) (lf 12148056227) (lf 12148056227)) (node (lf 14832738445) (lf 119853881704506) (lf 14832738445) (lf 14832738445)) (node (lf 202317723664432) (lf 1130512368053829652) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 647179) (lf 116553870163979) (lf 1044928579018031146) (lf 647179)) (node (lf 129753983303820) (lf 8486484153190006341676) (lf 129753983303820) (lf 129753983303820)) (node (lf 1108004269683425430) (lf 1026926276613275712) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1720444884563640382) (lf 1130496975964553252) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84022336846697872777953286) (lf 1080980466318344199) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959775259) (lf 8855355988668131672116) (lf 3959775259) (lf 3959775259)) (node (lf 53332690018337) (lf 1117004865827848268) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 134706147213360) (lf 3260715) (lf 3260715))) (node (node (lf 120957017686156) (lf 7822230218754297856024) (lf 120957017686156) (lf 120957017686156)) (node (lf 125908377182403) (lf 1035927976699035702) (lf 125908377182403) (lf 125908377182403)) (node (lf 8781695141208057757862) (lf 1130494775062216712) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424613) (lf 81372987424776) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074117765) (lf 1035922481624170540) (lf 107762206408726) (lf 11074117765)) (node (lf 1368103) (lf 8486313016404165951532) (lf 1368103) (lf 1368103)) (node (lf 131956429389968) (lf 1080990361923141690) (lf 131956429389968) (lf 131956429389968)) (node (lf 2056439) (lf 1130507970141470742) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 136347495383051) (lf 1071975465952673840) (lf 1140957193)) (node (lf 16040452267) (lf 819754093060210740) (lf 16040452267) (lf 16040452267)) (node (lf 15101272277) (lf 1035944469373550664) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 1103509463061299236) (lf 3383707) (lf 3383707))) (node (node (lf 48929945346069) (lf 1026943869671735392) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216705591) (lf 8486511179185817124916) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1035944470984310868) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 16846274670) (lf 3178821) (lf 3178821))) (node (node (lf 10671579287) (lf 864774695634288664) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106405347334) (lf 8486529194683838267446) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136904835916005) (lf 1130522262853320712) (lf 136904835916005) (lf 136904835916005)) (node (lf 3441009) (lf 118756383326216) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9739988966106397196292) (lf 918833289358835764) (lf 104464342564896) (lf 9739988966106397196292)) (node (lf 11141415048) (lf 1026915279751823404) (lf 11141415048) (lf 11141415048)) (node (lf 48933972254741) (lf 1080969471201968192) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 137999044444186) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422740499) (lf 105562445267008) (lf 122059347443786) (lf 3422740499)) (node (lf 12148170899) (lf 1026919677798334516) (lf 12148170899) (lf 12148170899)) (node (lf 1558295504352788506) (lf 1117015860944044104) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 1130531060959739942) (lf 3260687) (lf 3260687))) (node (node (lf 119307280490633) (lf 1117018061242564708) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738356162593) (lf 98964503085108) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1080983765792981082) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342667) (lf 1130525565414785092) (lf 3342667) (lf 3342667))) (node (node (lf 12953329823) (lf 8412580072309605793816) (lf 12953329823) (lf 12953329823)) (node (lf 1663051) (lf 1026926274868150330) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 134699570036748) (lf 16175177957) (lf 16175177957)) (node (lf 3219847) (lf 81373255860236) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 8560199054298754662412) (lf 1597573)) (node (lf 12013838499) (lf 8486457120597125791768) (lf 12013838499) (lf 12013838499)) (node (lf 1495237412451287052) (lf 112157300195386) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361574202983892762670) (lf 1103472078591655956) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 9887797105876965343236) (lf 954863185889493046) (lf 107763280150566) (lf 9887797105876965343236)) (node (lf 26941055131685) (lf 1026915279751938092) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577667271) (lf 8855419045659984740416) (lf 16577667271) (lf 16577667271)) (node (lf 136905708437720) (lf 1103489671583268896) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136283283) (lf 1026932871938015243) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 1008905279020531764) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 981896876067078220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 138001460478000) (lf 3277089) (lf 3277089))) (node (node (lf 10805797005) (lf 7084324427007554584600) (lf 10805797005) (lf 10805797005)) (node (lf 8338874188302428700867) (lf 8265006136212335362102) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 136347898544234) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244383) (lf 1130534361910591562) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630585349) (lf 94567328710700) (lf 8191246162823429537812) (lf 4630585349)) (node (lf 125906229436579) (lf 1116976278525526040) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989323) (lf 1026943867054456890) (lf 6375989323) (lf 6375989323)) (node (lf 132507124990184) (lf 1130531059751780372) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81605370723245044590002182) (lf 119856096297018) (lf 118758665027626) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8486529189186280128556) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 1080969471202246720) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 16845668388) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 116557561708628) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532539) (lf 8412670159695316156468) (lf 532539) (lf 532539)) (node (lf 1585320401457315872) (lf 8412724220483030745172) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 16443277380) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 8486313005409049673752) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182341) (lf 918834386655871030) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 137997836484616) (lf 1908841) (lf 1908841)) (node (lf 3408231) (lf 7969669054559328321544) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221798021) (lf 1080958477897957420) (lf 127553416003606) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 810742499382820908) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5704933395) (lf 136347495776314) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 1130512368188047382) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 105557948628999) (lf 130854635290686) (lf 3288473609)) (node (lf 1071961176664260774) (lf 8412535051706494795828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101272217) (lf 116556688949320) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 16443031590) (lf 3260681) (lf 3260681))) (node (node (lf 18143619751945) (lf 123154631311456) (lf 18143619751945) (lf 18143619751945)) (node (lf 96114251522628260181950494) (lf 1008905281033994292) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 9150666041026793046100) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 1130512370872401982) (lf 3211591) (lf 3211591))) (node (node (lf 14966579351) (lf 981868287690752024) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 1035927976967716918) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016103) (lf 1130531058946473992) (lf 16712016103) (lf 16712016103)) (node (lf 3359091) (lf 7305793433487435923464) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205143287027277830) (lf 981883684142137396) (lf 118757993938976) (lf 9740205143287027277830)) (node (lf 15570616456) (lf 1116987273641410604) (lf 15570616456) (lf 15570616456)) (node (lf 1531270608053633044) (lf 8043699256020504772672) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 1130511268944838682) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 105561572507659) (lf 130856380121176) (lf 12013707411)) (node (lf 1482805) (lf 1116991671687921716) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 1080989262411497544) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 16845717546) (lf 3195157) (lf 3195157))) (node (node (lf 972865490711134356) (lf 126450951569419) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953567392) (lf 864791188308705334) (lf 12953567392) (lf 12953567392)) (node (lf 9003074085041039229124) (lf 9150666047623862812768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490125) (lf 1130534361507938372) (lf 3490125) (lf 3490125))) (node (node (lf 10805780625) (lf 9150449835259330035736) (lf 10805780625) (lf 10805780625)) (node (lf 58829979639883) (lf 1116998268757737530) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676909) (lf 1103486371706159116) (lf 15906676909) (lf 15906676909)) (node (lf 3408255) (lf 8560027917512914272268) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p39609 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49cc7ab8f1b058a3b6c7838dbb088a037c8f18f0907160f4c3ae87650d7a1b2c36c872d00f6000c12e528583ba01b406952838e52071c940c6c524ff1bd405f527d81260b5414b82af04ed49ee05f86f10dea1af436286d90ec248d691a807aa4f31f943b0527183ba3b1c1b5836f06e20c44176873d0d7a1bc439280bf04be49c293bc533096149d639687a30ec949ce03380691dd549c60c48e72a4df0974936c213053549ae10c825ca4d3494c03391e31e52499e2558f2724cb165c93051e381261a948f152638cc6195c196838306cd49861c583d8a4bf067c74b525d841214ca92dc54f0969494e3528441088a489e794916d1e4d45960279164a397450474b4ec7812a472a42dcf5705b23b1c9089253244e06e41b5836f04d63c6c1c181b900de216a913cf5724a63b1c90882d900de489c0e9836f04d63c6c42dcdfd0546216c92cc0ed01a5216e432885b0c26215a913c2d907060d9c1b58311064207840ec8f1b0596023c6fe82a301b63d3c72a844700ca02fc37886bd0e7a0ba4318922704e63d4a92bc08f0546036c0035255a2da3e22929cec72422474c77f52518e1204da927c0ef01ea47ec73a524d9d0245b4741524b80ee000409b523da47a02fa924c09d05ca491e37392258fee1cfa90fc09901a53b1e91282d90126487c7ab8ec7037207840ee81d903a60e0c1b3831104de39549238f1aa483490405f5247a466489a922c7e50e11490e6618cbf0c2632ea920c709247f1f9437a52279b86019416280df1d3639e4913815901ea1bdc8b081369d8f0b64763809300de034a91ec6f905d648ee3658744a47348dc74381cb1c8548de0e181c71ccd48d600283d2800f0b1435282e523921cf4003806500d21af47268e5f0e6245b414785eb1cc148ce046808f1ce9489616c809300de489476380d2a4633afc14f8efea45f1dc4202522d8fea1c12912cebf244a3c6a901c065240548ae032803d01ba0564914c077238702fc8e186d8a44b3d5c16c8093243e3bfc10b81d303b207740f081b90d4e0ad414f9224a44f39547a78065088e02fa912c0930d4a3954032922523c63d1a912c2cb011e1a9422085eb15720a3c39986c10de602fc0708e6f09da3aaa911c36724430dbc0e983829d8f031407291b49b673b1c6d983e31d95487e111829aa43b16241ec521786220dc490b521b8582019c05f91c90dea0dc436283670e520c4412d51d18d4a47248e091d0a4330b64196521785ca45a412d52158fea1c92909c7f70e25484635382b70576025c16a920ca41f0aec906c21d0535482e3fa875ca4131c640f7520781c207b405f91c30e3146f6331865700da01bc19691bca40b1af436c8076a40703d4900c0bf0dea47fe36291fd8e1204e28fdc1d9235547e607d814ea3ef096c8fac70b0f9e1caa8f9c13700ee47c638287f50db147be38d91ed8fee1bfa8f5c415080547a63fe87dea3cf03848e451d3812e474a8f2c04d02da021a8f1c429081d478604c8412a3bf1c3410c825b23bb1b2c39651dba2da12ea8ecc7ff0f8b1fe43e251d78e5a475605f86cb0df1472e35291caa3a70b5414b51d1a2823ec28e7c0952395473610c825aa397040c0cd51c985ca471e05f91c58e7a470e3fa86f0a3831a94221843f237f3e448b68f9ea37b0334067836ea37703143ecc0c706dd1b4636887d8a37319f43e9c7d30d6d46de06391b587060daa367c7eb0d9e1f5c31951b381c6021a8d8c6770d6e449434851af8a3e14e28d6c249061146ae35291a9812a066a894d143096d0da633b912886cf0da40688366a2ef0b74316474d8d4e0d84316863e8dab132c2e991768d3f1b543a642278ce2136434f4225844a089c335517f8a3245fa8d3c47b0da71e2434a86d30fe146968c686d78dae1fea8d1d1750d2946860a4832ca33f19e42e58690a33b19dc35c47478ff21d1a8cdc67323351b5e36b87e70d29466e179830aa3332a2c19f8a76a32f1a1c8c151958cda179c34e47a78ff61b5c3d385388d3719b434d51938cee1a528c8d15f0069463e3c2847aa31b19fc35c47498ffa1d228c5c53923131e0c3fc87a8a30f19c423084db0a2e048c2475185897a14e28c1c66d0d3d1f8e3f1864a8f0b1fb43c247818f021e4e3fe87928d37176c34d5181805e00c42b2517f840a02940d9517d8cbe1944899517b85a60a528bcc6b50fa718cc3fd87fd0fa545de34891758a7245ce3f587ed0f5545c600d8031078545be1ca840aa2db02641ca8412861319cc184516b85d245a639287f50e79459e038868907b9459603580e902e6021a8b1c76322c31f3c385515f843e088433544b38d1212cc8aec07107b9456e34186a08a7b147c29e515981d201ac8abc179010d455627591412291454e0ba84e8a2a3180435846a38cda1a8a8a7c54908b1102e04c840a897312e432d84b2a29b1534358514b8a861ac28a4cdd309da376a8a3c6730492161a8a2c4b509661a248a1513d81320e3c89e514380e20e341ee514183aa1524299513f80d603ac043513d8846102a89dc46b08da19a432983092273094c11f8034a26f19ec2678694a26b198432991338a321ac2898c6930ade44be3f487b58ff21ed2896c6690cb609ac196512b8cee16e42de85bf0c0644a634991278d6e44963f391238ffa1fea890c67b0d29447e23284670069447611182d304d9) (ReplayFast.packedGroup 6 0x1a942c8916d1e8d16467ab85970432019c78d82c51f061b3430a828f0e621ccc35e86c10e7a1c9c8e6831106ce0dc417280db0b2118567ab85971e361a9430a861323c648447038abb1502036c0c4921a8d9b3d5c2cb8f1b054616468f18e068a430c448e6433b8d4a39cc741859722da3a02173c2e303ba3b1c919820f0b123c6c42d8f57088217ac19d8e7300ce16342cb8e891d020b9c14e829f054639c46f4827500ae36ac06f809300da039c8a183dd015e39fc1c284a1082a00fc742840507da1ddc03d86cd0dc50b9e0ee8ec70b1a3a2410c8067058a0a3c39887330d7a1b0439e8727239a0c441b3837105ce0b9430680df159a14846d5433b9eae0b8c0ee820f1e36216c1a5833b0b21164e35280e122823a422c8cec7246617ac4a58ef509563bac2c8858b24e63bdc2f58441058a1a9c2c982a1066e34ec53d8c610d7a0ad4120860d0e7a2bec1a282e68b271a9c3528593045a0a7c15a8ab8929711042c482c50d521a9c35286610c9e071c2768d750c1a35c431f85e31ace339c4a58eeb22863b9c25083a912f9252e352894b0716101c3b886c10de602fc06a80df252636da69dc6f10e620a3c148821703123ad405f827501be36da19dcf5705c607747639233041e3c6c150833a8b2b179c31f45938d4e1a946ba860d1ae218fc2f385e31ae6359c2b7919d09df448c3d9433b8b1a164c2ca821900ce17ac16286a70d4a0a3c39887330d7a1b0439e8727239a0c441b3837105ce18345668d7518c20ad412284ef067608b46c6856f0c9647a43d94c9d866e30da4bec48d1a750b8e0ee8ec72466083c7ab8f1b058a216c3528edb1cea019c2cb8f0722da12ac64e8f091e2211040e384ed017e1bc437986f50d7a1b04362873d0e261ca44be825b06220d9c1b882ed0c1a18146ba420f83ba3b1c7ab8f1b058a216c352820f22da12ac17187cd1db63c4473a8f09088e2ada64ec06d01aa038406f80db1d2636ec8f28df4956f07742558f1109da071c04880671d8e2adc05f80d501be4a4c6dd4ab78122019c37986f50d821b14389872904ba25f6007818e8f9b025c16a8297053649f411a82790a4348440ee806d0d4e01340718275010e0ad40b682d523690b8e0ee820f09563b1c7ab8f1b058a216c17185210bd6252473987cd1de925260478067043249ac14787270fee1cca3e6cf5710b63c6c10781dd05c614842f584410506023c16286a70d4a197c32b81c709da252c6b58ab90b6a0ad413a87cd017e1bd43628ee10e5249aa3e6c0df1b85148604781dd09561a948b68ec700da3a0c7768f99038e0864223921b01aa038406f80db1d4e374c8f28e0a85c7023c25586a522da3b1c162829d053e0a8c4a4862f05c20b8c2908e831dda3e640e3806724d6111c8eb461fa47e1ca2290c6a5088217ac4be852100ce2adc4a54521888217ac4be808f0d4a4a0c29086c50e5249ac73980e709da116464e852584120e0a290c6a50dea1f3405f861f038e14840e085251aca39bc1048c9c92fb023c7088ed51dea024c02b806701ce02bc9358415086a1c9c7bb86c1071248ba4a4c4ab1d8e0b144a484410bd6186c3e686c50e5225f477a898b80ce49aa4bec6a70d4a262c31f85dd12fa45546b5498b8d4a262c6b89155a4d62ade2768e7292930a8c04784ab0d4a45b41628e0b1dda3e64033926b088e1c9c39486c10d8a1c4c37a87cd0c360a1c352916d1d8e3a0c16284ab1f32111c0e380bf031a03840798ea7034e38e2107cf1b12920a841078949011e216c93981dd1d8e3d5c78d82c5156e39cc10c926b0e4e1b04399828f0bd6478c7414acb8c0e35ba55bc6a712920a0c55b82b5041e023c42d92730cae197c2de81dd1d8e3d5c78d82c501ce478c94691551dda086493587270d821ccc147828d22d64a4c565516b8d4a18c43038f9d1ade09d40c48dd301be486a8aac5eb066e3152565ceed1ba649ac06f916a956f083c4a4808f10b6195c32f85bd03ba3b1c78d8f570d4a2adc53c8ac515960a2c2f5861901ce478c7768e830312486c07080df25264554753420f83ba3b1c35481b303ba3c6c7ab86a524e2083c223844522823e22938cec701aa037c06d92931b49083e9088949011e216c93986570cbe16f40ee8ec71eae3c6c16286a5250a031c1b59271041e0a8c2999282a50b48444a4885b0cae197c2de8f1b1eae023c93981dd1d8e0b1435286610cae450494182a324e24a742585283811e37cc6f48e11250649aa938c2c50d4a2adc53c8ac51596181c938494990b649cc32b865f0b7a07747638f571e360b14352929724fa3b6c73a8f071b76111406f92871bea4a3c1f383e31e1a3c1489e8f09253e03b48a0929d250a3c442768948a53f1aa40d9529d83ba3b1c03686a902de153c108836123f206d294dc1bb017e027c94cc6f10fea1b92943d299252e216c93e8dbb1e0e024c94383e31e0a039c21a8059015d4a6694b885b24fa36ec78381dd1d8e1aa43539211056a0914943805707ce0f8c7868f0501ce10d41e5848908a6153c0d8527d812e0b5414b927d24214a5e0ee8ec701d64a4a94ac0db05560ba2949c06d0d524a44043816d02d206c2948c6a9009a013c0da528f80724a2403d825d0db2004c35e875d07a54a3622084451f054a2e3b380bf0d9a1bea944c7250e5a1af436586d90eca48d2943c85b24fa)) (q (ReplayFast.packedGroup 6 0xe1490e826ca607023c91a81cf03720b249158e9aa5ff4b6c0c392b125fe17ac77f52ff8622018c97f93030b1249847ab85af1e854c0e06880cd04da18b410d8ed8a5ff024496d9235039e07640dc80d1260618b404892db00c6162493085af1ebe3a9497f8f06a6073dac7588f1725ff0b2491552f787c60f4a91acec71ca939ae06880630c5a16bc96285891cbe39ac1f49234a58b03442d0862c91373b1c0ec92c51cae0b340e78e4501ba4bdc331865704ae0cc40c392b100c60e04728837711364afa962c1cf00e64b14964c0dd1ace3a5a962d2f7039e076c76381b90192018c97f82cd23e64b140ac8e1d1d5606846f6808b24da1cb43d192c8a4db034406491cd04b649b474951f380c6492c3d1872d04b6003c00191f2a497018c370870d24954c0622391c08c3f187c12f52ffa5ee07640e781b900c649f474e80dd02b201dc36c87f50e0a04f25e6c6a5179a0d445c352fd9d4e45b475252fb80c6056409e52f9817e0d7437b87cf0ea54bde97b81872562073c0ec8ec700c6391472b80dd059a0e049788377257e22ac1ab88fea57f3b1c0e78e4503b2395c1bb81db1cce4be40dc80d1017e4724378829d0fea4a1c39e8e4d05da0a1c31792bf1801481690286f0a5f31a9421f84431cc245b472f52f7839e0764031831324fa3a7406e815900ee1b6436d87f50fee1bc438286e725e64bd61608f1ea5e707640e78e9d02b206e403192f31c6203c409c52f383b2073c74e80dd03b63d940dc80c900c60684700808b017e10fc221916b1ec14bc678f83131ca14bbe07a81c3011e0ce4189818d25a6491438a52eda54e2fea39cc6f9051a1e8c39c52eb9d763bec974c09724194b9e74583391e2d4b9610e82b68ecf1d543b35299a53202fa971c6f3017d4b8606e80d71d22067c6f952df81e603c47398ec71c954b7677d83391e3d4b6e04b82d2a58b055496252d99be207b2732cea91cc94b5e03180d7013a01e496ac94b0dd14b4e07a8136a5a30d14967c33f15f54b368d580fd036d4b2e1a0834517f54b2637c86ed017e10fc221916b1d4d1d3e3fc874ea58f018c06e81bd03da04dc922871ca58b057c72252c38e721e8c37642d384460b4c14d52c18f461b2295fcec703b618a473386b31cd94af602681b69d533aa472281651b513aa60ae815b1b5d39967328ea902b2375a95dc45d0992469a95cd1730a754ade33b86928f2b1fe43ca47eb8fda1faa95ace7b1d8e395a3c1c7f90f054ac63128e7925623cf2959c29b1e054ac676392b32562198c32b832aa567198c32b832b254f0dc495492a718c14ac61be92afa5522fea956c067239a096c9368e74a5571ca412d52a9a5520d341ab8cc0a5532fa41a88ba4a54f0d4c5c752a5839e034a951c20907014a8614987350e661f943fb87290e7e473493583530b120bb43178622a53b35cc7b052979ec211047b55287812a4a1a947c1d906dd4a1e14c8297005e03448d5528587de00fc03d52838b8644c2763c1d71d8d49f601c803b1c020684718527185ba083a931c435015d497616e863b0c511fee3fe87fb23391bfe37f87f70db5495e73a85eb1d0546de06280e9236d45268a48daaa4471a948a04625841e0b749118625041e0b748de86630cae0cb40ee836b0706493c316859f04fe09e4074816d00a2021a927c65f0cae48be31686290bba16e23a6c2bf05823b6a312c20f05ba48bc1c181d306de09ac312863b0e99490e0328f11249e072c09f522f86ce09ac8bb51e980ca48fc15f859123d23e246ed922f1f5948fe0328dbb1e2a3c1c917c15907d201fa8f4c443087e373c8f48f8285cf110c21f82e6a44b03f48fd4e219c42054c7244d3b9a76390c0dd8e449bfb1fd4398497d9bfa25f46fa521b8a8a12da8f4c6a522da35cc72f803923cb056403b51c78d4a3c248b68f06a36b025c16a829705360a74109921aa2d71a942078d73082a00e404f51578432165c130515580ce473412f85971e0d3bde3f287289d6b055409b4e5b81be036c6d24dfd85560a8c75b4df18e3a252e3f286dc8f9b019c4a546cb8bd63bb2362c6a508821114173ceed22da3baa171c0650d89083e42d8f571e36083c17186cb1dda1a948b68eeb088a392c3318657065a498c1b381d30d9a0dc416a87cd1db6495c17346cb841e3d5c78d82c510b61a94331865700ce46f4196926306ce46ec36680cb05aa37c48b68413003e00c41c2838f23f637f472f8e5b1c9a11142cb926b0e5a1b2c3b283d307c60f7c6d491571cc937f6352916d06e23bfc7a18e79088a070c92b91e31bf937c61718f469bd303b46c6c54f042135ce352809922da103c2148e069acf038406f8dae9acb32e4921860d19811b1605f86f50d8a1c2409f4d3b837a070c7374ab98e66489417442e3841e395442d820f24c6074c32b8663065a0d9c17181cb0d4a49747a742e390b6083c93186cd05aa195c331832d06ce0dc41718f570882024478d82c50d4a198477f92571bfa067c73c80f522823d3c2768ab901be370c566c04d1577456425a4ab980ce1b0605f86f30d821c4c0c7497d853e37c24a5c03b00ed1f3635281cb24ba3bd2366c6630cae074c196836e841f216c3e6820e8d7b3bb42cb8f82841f083c17146158fee1b9a2c8d1c705d10b9e8f18df285c7216c770420f9eae216c0ee8ec7041e0b9c19d82e32466) (q (ReplayFast.packedGroup 6 0x2e5492d8b8e93ab06e406880c90d4a0a6c14b8033053a104c8e484411f31272603182cd0626037c989835d011a02dc0dc80d1019227544e491d10d66111c97c51d1a3a24b9c98dc29d052d4c4e068862d0c52162431792ada626097a1aec2cd016e06e406880c9114e4ab439287290fea1f9439e875106ba1acc74586290c5e39dc06f82eca63303444e4833925d5272635289c9170d4c469888f3ca62f0b3c03180df017e1bc437a87f50fca1cf439482ed04ba18bc30285891ac94c5616080d10c5a18a42c4862f04ba4c4e8b482eca623034409a834f0d9a3a6a987c29b1d254c0e301820e8a3b0d3c09a80b701a214749818e7b0d9a39ba986c1d503c23a72981c51d06e24c0c79e47e18ff21f843255307979a096a981cee1069e04d406886cd06ce0c444ea82c11d2d2f3639687a30e1a04fa28ecee1069e04d405b81b901a2032403186630cae1a9c1a582cd06260cc45e692a70a3a229c046924103c63cc406f91f302aa38ec92d8b9506723c4414d8297034e4aae10e82baa4b706e406886a524b6097c39687a30df202fc1ff86191f323ec48b6924ea4b703442c486130c5a3ec2920c313059a07544eac0f50372018c09f870b0f9e1cac93648a79d0e0754737451d86262f34166834b026a02dc32b86610a36078c28e88a706a2147c92d8b88914f229c28d8135016e06e403186a50cae198425d916d1d0610fc4ea80bf05c61bd400787e52555275605b80df1ced14761a58135016e146c0f18bcd0372023407a89c906a207d40fc89d517aa147417180751779272607a808d03722e54291851f05c62e240fe89c900ea2e025cec6a5179a0d341a98c3c91371a945ce8ca106ae2fca1a7c34f1dc2226c188836723ff07941c1435580c649021a7c34f02b202dc1aa930323fe39ea981c1b906aa4c0c0ac80dd059a47ca981c355016e0d3c0ac8e7323ff03d4963435986720d621aac34f23fe0d5477152e192961d021aac0b71ce60d3c0ac80dd03720344064806303da4b7c38f835506721f3c76d8743052e0a741728edca5bf03d40469250a3ff02dc0ac80dd0372018c1898e7b01ea47fc0f6434f86e20d3c96f8ee0a5670344064821304324aca96fc0b706220d9c1898e7b01ea056406e81b900c64b7c0f791ffa3fe1c7296fc6a903ca02dc0d9831106ce0c4c73d80f5026a078c0ac81b9018a018c29a81390e0a1fd436c92df26063d8c24d8f5f07c64b82981c535018a0fb4970c453086a3d6a96fc15901ba018c03f5251831a47fc38a5241807a01da91ac15901ba0b048f94ecf8b1218b21a7c34f1137018c0ac81b911364b4c38287f50db2056406e81b901a2018c8f9807705820b1c01e92ea9137056406e80b7037247cc1608e76869f1aa40f280b70366056406e81350372018c739808d01ea4b4c38587090f9e1f9437b8715031a063c1a791e31dd90d3e04681b90cc6195c2768ef503c20cc477192a7069e0ffc05f40b78372034406486a503b2076c0e7889b246a02dc9208ee31dea3a447678edb250e0a6c14e803308263bb4048925106ee3b72928c1591b664b840f692c70e3e4b7c3e78e250dd6068404e8df2a483073c0ed81d91d8e034406486a50d4e4b6c98191db248210fc22384432382471c31692c50b5e3e347528f5f1f06103c6b991e308460e0415b8f271ede0ddc15183ef1505476e35286570cc2023c04891db1e11490696d80b7246a073c0ed81d91d8e06e403192411e063a4c06e8159260e02fc37a930d0fca00049285307a5b6034432b866105a24c1c78b530da46a073c96d8e9302b203749025241a46a073c92081591d35490698780b7246a07640dc8063261a000493e813705924902987c1cf259301cc964530d839e01cc96481d9261206e4985c06324514c2616482bf1e3d4c1e31685af097548160319204a60b37b40d08e1ca607076c7a740b783b602dc7a752f381a210f42208f891f6247962d7862c816f226c0e781d90372034406480630d4a02dc9708ee31d220a147678edb250e0a6c14e803308263bb40488edd06ee0b0c8e44ecf913636cc1429235039e3a440ac81d91dc64b840dc8063011e0b249144db3807200ec6f981a11c490b9e031803f07de01e2142c6a505cd02de91a81cf01a2032435292db050a02dc21f8447088647048e3862d0b5e4b147c18f8d1d4a103c6b98159084600e47b78f2707de0a8c96b4285a46a073c0ec80631b661d743fa86d9050a00f476791e51d393b3e142803d1b661d743fa86d925b648d40e780631d9e3a4c8f2c0dd23c947a61688f169d9f36cc3b087e50dea073c0dc808f26050a166d987610fca1bd496d81cf03b206e477f8285011e4c0c761428583b248d496d8eff1b661d8c3e7870b0ec21f9437a875d0fea1b643728311030e4ac40e781db1d8e06e406880cd00e6086c13682711d9e3d1c04885eb1eae18a42d7862f26063a749798f1f01ba0a148f4530380c60b2474d80dd017d4bfe96d86a70c5e18fc2d78f071e4e3a947af82c901be3d0e1bb82ec9d9f076c76386a50cae19848ed4db38622034406680c900c61a9497f93031b66086c1368f4704e216248b684131ea63d0c1c283e907a536ce064806300e61a94767916d08263b2c1c2838f1b660f42981c06303b20c4497f921d25b64c0c77f521d81a2033406486a51ec245b42098f5f0066) (ReplayFast.packedGroup 6 0x18bc0f192db0dba3ada76ac09b03651b76031803d00ee1b743f2874105d23d0c14f8f029d6f078c96d80b70372018c76a81df238239247618e711d6e0ce496f51c184e2078a76ac2711da90bae1a780b703c64b6c91981b901a2018c31692c50b5e0bac14e91c1057e0a8c91f924d03c23eb470891c523c61b647cc87f525e6498e37880bea47f48fc0ef8f4ea49b0bac8e082a3053a078c96280d10c5a16bc92691c51ea5493617591c105460afc0f192c501a218b431781e5016e4b6c91981b900c61b6436e87f50fca1bc43a080bf25fe3d0c21e8e012483478c7b0523f82b239528e2c0c50192018c03f82e700ee0fa47b7803724c6381a8e0c1e301a218b42d792c5069e18bc96d80731e2207840ef89c91e0639347a192e1247d0bae35381e301a218b42d7834f0c5e02dc96d92330372018c8e282b723c60bac7888f071e12078421e89c90b210bae35381e325b6471415b91e301a218b42d7834f0c5e02dc91981b900c60afc92081e123820bac1bb8e811d0610f491e524183c6034431685af016e4b6c91981b900c63e247cc843d0b210bae15f86a703c64b1496d91c5056e478c068862d0b5e0d3c31781e5016e48cc0dc80630d4a0e048e08377067248f41758bf317f61d0439f83ff0fca1fdc7ce8f830dba1ccc1f4828d000601ea8e2c1e301a218b41a7862f03ca4b6c3128381139247041bb8a6b152a0d5c1358a62a383078c068862d0b5e4b140318f651ed23d7c0ef83e91cae0ba40ac874500fe1e8c3704e6b86ee0ce4535434f83ca078c05b80d10d520d3c223843f0886470431685af1f06478c0d9434f8c5e02dc0f192db246606e403186a7069e216c31f89c925b609c4360434f816e078c96d92330372018c1a789c9017e1bc43fa873d1e863cf24e4d30905863c0a360c0bf0b221bc43fa873d1e863c0c14f8ec28a3b471405f434f83c607740f292db07060d9c188834f057e3bfa1a7c0b703c64b6c91981b900c602fc37886f50fea1f9436c87610e1239ac0ac92d31cf1078e05b81b901a2018c1a789c903ba074428e86290c5e49040f18e731d223b8c77a8285011a037405f86f10fea1cf47a18edc83c7034428e89c903a20d3c064806303c61b0475580dd1e620ddc98a821304320a6c78846c1a482034428e862d0b1227240e880b70372032403186a50d8239bc06e91d7249a0a6c0198213082632740488e82a49b48cc73a82191939475e352843f08864932360d24101a214743168589139207440dc80630d4a023436092b323ae327421f844325f94ace06880c90426086498746c1811a078c92080d10a3a18b42c486290372032403186a50cbe195c06e92b30b7e16e41e6916d25ee084c00782190536471c21f84ed0d814bde3178c9d04ba10fc39287f50e7a3d0c79452b381ba02340f1924101a21474314862f0372018c97b92b3017e0ddc8e2d1c505d94bde068862d019210fc22192f706ee4c5410982190536471a97bcf350b3e3c9a959c0d10a3a18a431d8f3483c74904068851d0c5a16244e481d103ba0d3c0f181b900c64ad474e92b31eca023406e8c9d25eb1a9421f84431ec245b47af52419392077492082cd25e949064e481dd1dc60b0c76e451d9392077428e916ba2d60b3c1688ee2a2d73be41668f6a8a3b14747ab48ffa3c6385a28ed241139207741a780b70d4a147477a8f651d0e23fc788833922d611042229255a4aa3e628b5c8ff1e22086405b8e87011a06e406480630d4a02fc37986f50fee1f943998761052617ac7cc916d08263e241c2838f0b2e37ce97b8f7691ff02dc743808d0372034406680c900c61a9414d80330426104c7cc8441193a16242cb83dd1f11147692089c903a207740dc80630d4a111c1c0851d11fe023405f86f50fca1d846f9916b1d223b8c7768edd0d664c42975c377194145ae8b581dd03a20e0406880c90d4a084c10a92b305364bac3598e931e124c461bb84ed194145ae22381b900c6023405f86f70f9e1e8437a87e50e521bc43fa873d03ba07441c08c9d04b60c4498b86b322d64c4475384ed17394c5e22381b901a203247b08f031e3e13b414b829d05d21834295516b8d664c441bb916b17394c4604684470d4a328498b916b89da3ca247fc9c903ba07441c08447016e06e406880c91ce639ec7378e771cea1acc1bb829b11fe084c98b451d939207740e88381088e02dc0dc808f0a3a39cc73d8e6f1cee08641bb93169be7034406480630d4a0fdc2098033070a0e3c14d8f051db647448e3451d888e49040dc8063011a02fc37b87cf0ea61bd43f287290de21fd437289c903a2077406486a50a3a103c2098415071e478c6f9931122d537ce0468ee71be600fc04f531180c64be62cb926aa3a3165c97b451d83721a948e892f90a3a3d8297cc6b306720dd41ad51d18d4a474474e525b8bd630da920c9c903a24b228ebc0df1d2d474675383390bd613b461b4c9da3ae09724e4c1e31ca9147627685eb19390d3e0f181df1ca9078e3318657026a0d3c770851d26220d2c19889c903c50d760dc8bcc83c70c4c1ae80f5059a0d2c09a80b70372018c8e881e31e9e4c6410a930693ab1a94220844525f927261a78ee10a3a4c4418981350cc6195c1a5833106ba0b3403180df262627248e889d51f614746189924106b9275604682cd0d4a27547888339170e)))) (q (q (ReplayFast.packedGroup 6 0x4a6c207418b8d4e025c94541899e9e062404680630a56062c15e82dd05ae490478192f51e3e035c01c82a3253202720c5c0070d4a18a40c58099081e104c226802701a5062e31685890c5218ec29584ed0512062c0c4808d000e4b7c7b08f291f3a0dbc1b580df06220dc476a8ea70d9a4b6c8f28f091f060afc2218ea08a5713b435283390a5600940108027019e0a6c45342899e9e01b400380630d4a13b42958289253a0b741b7836b06220c841b892f30c5218b48b6862f0b123bb479480df05824ab2144c06d0a5613b40c58189011a001c03186a5079a110c96492f324823d8406b80390132103c2098415070a027c37486e70fca1fdc36186f3002a0a2405f52f38cbe195c16e925d06de18b419085b8a59301b400386a5016e3c247818099081e0b74314929b889a034a295c0070d4e0ce4295928d012e0b5c945c29705360874069926181ce0aea8fec09705ae0a6c01986a508251e7e2c48c9c8a570ce42768189011a001c03186a5079a110c29580ed016e3c249738099081e035c01c80d3082a027c15e92988a57110c1e684ed011a018c35280b71e123a4c9738099081e037401c84152536078e1618efa816f197c32b809705a60b5c9174007816e001c06f8e77000e035c06f81e301a21a9496481d303aa49846b992f325ee14ac3cf8f651f323ec419c925a8f3f14ac979800701ae49846b992c903a61a943cf8c37187a47f4359928aa3fb1e7c0dc80b703c64b6c91992f3259207440e9852b01a2001c06f926125ee3dac38a87e50e1239b407a80630d4a04e403a8c068f3f4b240e981e3000e037c96d92dc8a5703440f1800701be498497b92db1e2e4b240e98f0303aa3c4435981d11c9a03d497980b50372018c352852b0f3e33b43f2807523f94bde8f28f26a5e7498400380df01ae35cc79492c909da001c0ea80df1e61498693092c8a4833d9470084ed24814b9e7888df509da478c78452c9a592001a7b5ce6d1ed603d419c8192a5c34b6c77f46fb8df602fa96fce6709da3982963ce6d08823982962d1c708823c5a8dfc6a5237d4a763528f5f1eca45b42768f60a51b471c2768f10a51717ac7b0527b8d6614aa930c1d103aa3aba92bc0bf0de21fd436c807aa49b12240b584e8a47f1054207521d82aa04e28f4c06302b204e28e2d2b124ae3a2a8e0c5eb080d3b0e16491e89d5f0f3432b8661097537ce37887f50db2018c6f6c03f07c601ea453c4131e111b762f58293001e0632175c2c906720044009819308020a4a003cf1b016e078c96d92330372034406480630d4a0bac003862d0c524b142c485af0c5e1b741618ded03a2075445380bf0dea1f943b08df31d4249847ce83d9070a104a750c3e91ac937ce05b81e325b648cc16181b900c602fc37987f70e263a047c48f071cbe0ce407a81930b2213b41518d731f05229e35381e325b602dc35288a71d023e247838f8d087e0ce47c18d7323c644f415182b71ede0fbc53648a78d4e078c96d80b7088610f44538f111f5a3e6419c83e923c6384415b8df29bdb1b7416180d1000e1a9c0f192c50c5a16bc2c482eb016e4b6c91981b91cde3a4c7578ea506720fa46b2843d1d4e478c15b8ded1be70a8c5364d6580c649ea36ec00703c6034431685af0b124b1417580b725b648cc0dc8063261a35947498eaf1d4a3aac15f86dc9acb0bac986800703c6034431685af0b124b1405b92db246606e403181d313923da47af8f650dbb0fa4221928b07ad001e17580b703c64b6c91981b900c6216c4e48007261a3a7473d8f6b1e063d940e88ea11cae02fc07a86f30dba1fdc2768713066e064a003cd6503c64b6c42d89c905d602dc91981b900c63d5c75080bf000e1bd47378e9307021f9419c8c0117f61d842f58df29d431104761400783aa3d5c00386b31e9d001e05b81e325b648cc42d89c90372018c05f86f70f9e1d4c6b2835b03a23d5c77f80b703c64b6c91981b906724ac414380069acb018c05b81e305d6216c96d89c906e635926f9cec30192018c35286b30c2637cc0ea8ea722da104c7528385071e0f4c1f18ea09be7032403186a51f3245b42098f89070a0e3c6f94ec38d4a2754223844503aa49526b2d2db246606e49868e9d1cf63d940e892f51cae02fc07a86f30fee1c4c36e84ed031d1b760dc92f5017e1bd43f28761243a0d3e18882e285d7078c06882eb0c52216c36e82eb03c60344314885b03ca0e041a78d6525b6272405b92330372018c35286a723823b0c7458f1725ce39ac5f98bfb056e47241ff91e31f3d3b0e05b81e325b648cc0dc80631d85470605b81e325b648cc0dc80631ed63b0e8e4860f8c12183c6604d6581a218a40f192db1aca3dac7818631053e3da41388ec29acb0b84068862903c64b6c05b91c117f64abc973826b1ac9470617080d10c52470460086071ead47060f192db050e3bfa1a7c1e503c60344175862910b60e0496d80b70d4a0d3c36e8cc3193e2ff465f82871e2e39d478186b303160d5c78881df1c9a3b560ac92c68dbb0ddc79e434f83c64b6c06882eb0c52216c4e481e5070202dc0dc80630d521b7476a834e8dbb48cc91e8cc317fa32fc30c92e71ed50d3e1bb8f6b069e1104222929c869f02dc0f192db246606e4031859085d7078c96d86a7069e0bac42d863f13921b7275bd28d1f2210f47cf46dda47e) (q (ReplayFast.packedGroup 6 0xddc8a08ea4a483001c0c5523f84620d1417248ff85a202340e28063017e1bd43f287290ec20f3447f8eed0d7a097400983d891ff023403180bf0dea1f943b080070d4a0e2c47f853307a20f9c91bc5451de123fe1c58063017e1bd43f2876111fd3dde168808d038a018c05f86f50fca1d847848edb246e3c1c2558f76a46f018c93248ff8b2e0f6230ec18903c60d2c35286630cae3c5c7cf809705a63be430e8eb707fe12ac1988e6d22824a9c07a83131daa3ac230ecf17012e0b4c77c834b22d607140468063017e1bd43f287610c3a3e44255835b1cd9187600386a5071618741f38fa90a8a14ca30ec06307a1078e0e2808d00c623fc96d82db23ca3c1c7d6861d0ec21f9437a81e3017d23fe00381c51d9e23fc7d684ab09363bfc76d8f0d1c9a47460ae9169862647ca7d6c35f016e3c1a1afc3cd087a0d7a767c2c3059a3b7247fc007038a023403180bf0dea1f943b087290c3a3dec78388ff05ae3b3a7bdc1c5011a12ac77f8edb1eef0d6c7264eff85ae062a47fc0631dd63c1c04b82d724dd187635280070a66018c208838b07b20f442c483e70c5a0b5c291c5451e1910461e6835f816e3c221adc0f506260b8a0c4cf4f0312148c1af841106b6187406b885b248118761af81890a4610441ad8f570596026498081c7011a018c35280bf0de21fd4372885b1e3e385c920435b838e023419c8f7701321a94209838f070a0b24141916d2602018c35380bf11fe1bd437b86f90d661f943e787a30ec21d4c3e8835b23c60adc5408f7b0c3a3bfc1708f269ef71a9c15b8a8118c21814632863f04e225f478d4eff80c618741e982e107c63c8a47fd3010592018c05f86f10fea1b9479c80990d4a23fc70bc2a3247e3e32208c5231eee0624291835f0822385c04c86a508260e3c1c282bd2602071c0468063017e1bd43f28761041e06247ab8063253a3b8c8e88f5a9c2f0a0c1a582de9acb0f8c1e844118a463ddc1af818908221a94291916d1aca4c0404681c71eae0b2c03180bf0dea1f9439492f9041e3b8a6b2c20f1ebd10460c486570d4a148c8b6865f0b7a0d7c0e3808d000e0ce420886b318b63184302929b18c9104620880d711fd104677c821905921a948b680992602018c05f86f10de61fd43fb86d90e660a3479c8ded05460e3c70b842b08210d7e352852322da001c32b866106be359496d8f0305b20dbc19084ba9acb06241af8f570a46026498081c7011a1a9477f8f7b057a0b54209929d1dc63c7c1c7859701be35947ad4f7b9dfe148c3528df381323eb21afc5231be60af4067835f1eef478c7ce435f8312195c352852322da0264209838f00624c040e3808d030e001c03186a90cc202fc37886f70fea1f3c36c87531bda1acc8f1833506be0c4425d84b1029e05bc0d94ded80c63e446f68f7e9be7148c0c49301038e023403186a51ef63ddc96d928d1d8602fc89e8df31e093dee04c800701aa035c973829b004a034a7bbc189069645ac352852301324c040e3808d00c602fc37887f50dca3ddc7bd8fad853600cc2094f8d807202827bdc6b30312195c352852322da197c2de928d1db6165c19a8c5a9eef026404686a51e2e0a5c14d829d006608742088ed9082a10a401e80a11c2d148e2768f468313023400380630d4a06242918f7b013245b48fe84131f123c441c78f77007e0f8c8f18e1101ae0a2415e82db1e623bd41518219051a01ec4a58734851302643528413004e0a243144f7b8a46062404680631f323dec15e82db05ba0b5c7988ef51eca3c4406f8219038a3e347c48fad07fe4a846304fad80c602fc64e86f10b121fd431191430db218ec7bb92851f593e3621e8c9d0b12163c311863b1f593dee2918f990312023400380730c5218ec798818b1f5a3c447bd81c5246e3d941b7832104fd3dee15f80df0c5a16240318f711f12479477a821924d6327439483ff0fca1cd41494f7181be10f47504f6f8c4618bc15085909dcf0bb48b491cc8a47023435281c709da4ab406582bd05b60b7416b85231e064a747b08f1f1dc6103c211841301be1d441c28ee71ed21cc62c4863b0c45148e95682d705b60af406584ed038e062404686a50e6245b420791e30846104c1c28f711f3a148c31d844925923dec7b783ef1f193dee1f483e31ef5148e03186230b123b9c77585231e4d3b9e031844325023b9a7cec0df01ae37e2773c0630ec21ca41e983e324d63b9a7b8c4ed038e023403192e7238e3c1406b803908864b7a398c2d705b60af40318f091e523bb406f82190a46188431d8f9d0ea23e0c8a18f71007e0fbc03d86d90fea1cc4150828c8ea3037c221858f1d41148e10c86230b12097464e87290a461f9463287350ea20a34170835aa5bf0f8c92b4d6587c63592956c4ed038e02340038063255a18a4316862f0b12062c94d8f611e123ca41b580df057e0dc417687410e8a1f943d187290df249ac05f8eed088647947c1529b8d4a4a6a964cc150a3e3022956c4ed0312001c35286290c5a18ec2c4818b255a4a2c94dc0990826009c144528b800e062c945929b01a601bc038924ea5373ca4353929aa55b13b40e3808d238e4b9c77d8f150886035c1618ea08317025c14d802503154a6e0498e0b056e0a8c41b528b9e523c241a586a701da039c7538381114f382c15b852b854639aa144c6a50132) (ReplayFast.packedGroup 6 0x1c4c3b8863b227a06243148411018e4c86201841508a94c46109829d26214c7e16a818aa63b0ce41898b86a44f1a94913531986a20bb27d4cfa909420d6c7365317811a018c05f86f30fee1c4c0028001031d4c460468063017e1bd43f28729000a472412d831117391efe3f087bea61f001c77f4acb959635aa986c3cd0cae197c2de86a51e3e3b7479c8f310d66165c6b75303811a018c05f86f50fca1ca437987f70e261bc43fa873d0db2001476d8f031a7601ec2c480010006188c0c9825b0c5e0d3417652439e1239341c592430e1e1d9c1e84d718d4a35dc6b886131ad94bf678f92fd1e714bfe03d86d90fea1d741e852fd8d4a0ce43598c3ca4b71a947c48f111f6245b419c925b1f314bce1c591c0a5cf07140e38f648c3f187c05f48ff8d4a061c35488ff1d6d4a860b281eea4830ce40c851cb8ebe3aa63fb8770881f02642074d3b80c602fc37887f50db201ec0018c9c83130714002808d00220e2c0c98339082100160c491cb0312001c0028ea905b24902002d2a126060012175c0d3012606ca002d2a10c06001417586a51ebe34ec8b69296a543062475492519eae0b74003924186d61a948a083829d53062417586a5000e14cc002853500e63d7c95092df0956450475481bb1cae03d48f492238e0a1fd49044d3ba2d600140c482eb011a018c7af84ab0936395c7b180f503860574900400583121a94003853305d6023403192411a763d5c42d84451e3e4a8496f82c507ce06ec0b280bf0de21bd43fa87e50db21d8403c800507a134ee1e686a50312001c29982eb011a195c33082db0c5a48dc2c485a124460a242a28d3b096e4bcc78f93091ed23dc47b0524185d60624046806324823d5c22286bd24a21d843f286f5017e06ec10792df8d4a3a72920c3cd245e490421e81890d4a0bac0c386a9249e0b74964c8ff1ec1493e1e6924ea45f197c32b82bd245d49061e681890d4a001c29982eb0cbe195c92083e725420b7491752a18a8a3d8a920c3cd011a018c95080bf0de21bd43fa87e50db21d8492083d0a5430bac0c486a50376493c16e8e9da2823a7269dc187037634ec74e928186420dba91bd2db0d4a14cc32b86611e0615141b78321096d1af622283cd0d4a001c2998063246e0e141c5929d0d7a4a041eb529d8d4a47828ded1bd01a548de22286a5000e14cc03183d107b20f9c2cb9236a4a30b141678edc85d7062417591cb81ba037c36e4f958bd62e3a36ec6a523950fe638987330db90bae1fc82ea9eeb0b6c1444ea587ce0f8c7ba4523830e06ca1fcc0990d4a062420781870d5210a430e42eb8a460ce40e28189011a018c175929b07f23e0c255849b1cc23e5407a815d24a11cde16d91e487f3062429182eb25361a9400385330a6a0ce416481c5011a01cc22083f907fe307c75292a11d6e4a74255849b0e0a1c2c8a084490fea1f3c7588e6518ba1c6439b81f305220b8479c52a185b64a82752c34b0d4a198c32b8ea509560cc49538bfb258f45041c04ea586961a9479391411d4a0e04956c37717f54a862248628a5371a9400385330a6a0714031843d250245042a28ea71f2a0594794837700fe37c40f942eb8a460b240e28189011a018c05f86f30dea1fdc3f287130e661c24175929b0dba3e0c2558e6101ea126c09c815d1f294a6e1758523059202340e28063017e1bd43f287090de21fd439e834b03124a749508ef125360d6c7c184ab1cc14a8616d86290c5a168491192fea53b018c7c8926f093603d409c815d1f514a6e3528189000e14cc29182c9011a071403180bf0dea1f9439487090de61fdc399833906963bc410c829307fa0d6c937928d0c4645042248381184a2fbc1a991cca51b018c3cf526f9f2212ac736435b838a02341ad42eb8a460b2404681c500c602fc37a87e50ec21bcc3fb87330e260ce40c480070d4a0bac36e8533250249bc1e8528187ce15147ca526f8e260234008818ca483001403d46dd86720b240e2808d0db90bae291833924820bac7cf82db25150bae29182c9011a071403180bf0dea1f943b086f30fee1ccc3898189000e1a94175928105b649bc29952419e8e148c164808d038a018c05f86f50fca1d8437987f70e661c4c141834b0312001c35282eb248214cc16f83d107b20fa41f385890c46151431d8fa4a503148c164808d038a018c05f86f50fca1d8437987f70e661c4c0c482eb248149be1e8854507ce3ea2920c00700c61a9429983d107b20f9c2c4862d0a8a3ea2291c1890a4648d635281870d5223fe8f1861da28206ca291c1c503121a940f1861d0a46111475b8441258a12ac04b82d3258e450436283131d4e48d479445238c3a0b440e28189011a018c05f86f50fca1d8438488ff25b63c242918f070956393407a849b027205747864523a5b60e2c00380630d4a14cc1e883e70a4523fe30e81891eee23fc0c481c505a2023403180bf0dea1f9438492411de3018c77584ab1c9603d424d813902ba3bc2920c09705a2018c05f86f50fca1c2437887f50e7a0d2c92080cf1d9612ac24d926f25020a6414e837305c94a0637a87e50e52018c019821304ba16241ee526f80c64bc47968e5102ba04f2765c0970dea1f9439486f10fea1cf436c82d1000e018c793926f053a0a640178213043a096c765831106260d5472f8151029d49be16886a505ca))) (q (ReplayFast.packedGroup 6 0x2dc78f8339000a1a9406a8f9d012622ec06982db0519004e0c5820f0316004c003860305ba0dac1b7862d0c520dc4188862f03260a2413580bd24a20fec20882851de910460318ee687f73ca421f8f3083270b7430180071dfe0a24784843f24a23c420c5c013000a1a940c58193260206441fd8339186e30f430c8fb122820e04758837717e50fee009819326021a9494b8f6522da23fa0c9c18b0026001c0c9806f0e6e0b6c14483fb1ebe10f47b043fb8c52001c14480050d4a0ce49458c37117e0fec069844d1831064e0c58013017602f403180730d4a064c28e92f51dc63d947af92df228212ac24d8e571cca03d48f487050e161fd43e786d90e5601dc935803f0b12104228ec00506bf0a34176c37d03c50a3633186570651064e0c9818b0026061c35486a5087a110c14692c91ec90a360098443087a001419c828d246a4a6a146c2830d4a1a9c7cc91e3056e38441518a728327004c003819305b64bdc144843d1e51064e78f8013000a1a94331865703263c9c913843f1e62450425583810662078e5ce889a8327004c21e84431e5248d4798418b8026001435286630cae062c98081911eae111422092c5012e0b4c0c9914111fe0e044ea916d09560cc47b083771135064e35292548323494c79c418b8026001c77f8f030316471c1fb843f03c63c420c5c44306be48d478840b79dfe3bea009c013041e004c00382dd06de18b4135801305ba001c78d80b7057e062c314862f06d60dc4301808d00c6494477a81c70a39062e78d80b7057e001c009818985ba0dbc188836b06e2018c8e687250fea1cf4176862f0c5102de003801305ba0dbc188834b00c64974144931f1e2a02dc8f28321246e3c1c1f49242816f3c6c003801305ba4c7c92e862d0b120a24784836f0622180c046818700c6197c32b8edb24a216e43a6861f156e48e2009cf1b000a023403186a50312004c96d89c9017e1bcc3fb87130ee202dc0c5819103263d5c7af916d1ec24704008818e8327062404692408323062c05b8189011a018c78d801325b6272405f86f30fee1dc437887f50dca001435281911eae4bcc7b0809923c6385c70041918316062404680631e36004c96d89c9245d062e9708012816f062404680631e36004c96d89c9017e1bcc3fb87330e260b6c05b818b0c5a1cdc2c485a11ebe3a847b4418b85b601bc002808d000e1a9419c88bf0326003c14682a3051218b4069928b0b1216840738e150e6e3dc470340b785b64b6c31687370b1216847838ea11e29004e0c48f1b000a023403186a5016e45ac05f86f10de61bd43fa87f70fca1b6439e87130e661dc439481910026062c7af8ee31eae45b47b0926b238216241c48411a2863d6a0c5c00522d6062404686a5067230dc0c9800f051a0a8c6b9818b0d963be20c5c189011a001419c8193000203bc35288bb187a001c03191cd24d601dc1888ecb02a2053c7b54013832206240468063016e45ac05f86f70f9e1e8437987f70ee21bc43fa86d91e36001400386a508223d7c7718f0322da062c7b080c70026450c7ad803f071201ec20183ed082a3d8c229849b0a6a149c7b24013812e02fc37987f70ee2162464e821300260a64201829d082a16443178454882306440c4808d00c602dc8b580bf0dee1f3c3d086f50fca1c2400284111df23bc461a4411832206240468063016e45ac05f86f10fea1cf478d80050d4a254c04b84110d7a033c2c48d711bda3b2c6ba86050b220a741ee803305313b2e35286130c1a4c6461b4ded8de21fd439e86a50cc6195c7658f890d6635d430291ea9ae3023403180bf0de21fd436c8f91262e450c03d8f7f07da3ea24a9c191016e3c6c00280070d4a0b7c78b91c71e0e0fdc0388f7724b61acc4a980d301da0e049758e928d7b025c05f86f10fea1cf430f8c9d0622084c5ce8299053a0b92208c09708223c6a0c8c189011a018c05b916b017e1bd43f287290de61fdc38986bd03220ce477192f91ead0646002808d03211af632b80b70cbe0f342de916b03123c6c002808d00c61a9435e8ee31e063d5c04b85971ad632746b782130c0e2b2e14c829d0b211af600280b703120234031916b017e1bdc3e787a10dea1f943b08acb1df21af461ad27b1de92b2e00280b70cae197c1e685bd03120234031916b017e1bd43f287290de21fd439e8f1b000e30d404b818b018e2b2c317859105da0a745ce82990622084c12d4acb8cae197c1e685bd000a1a946f68597159635c26f6c005079a023403180bf0de61fdc3b886f10fea1b643528ded227a3e7c1c59320986b0f343528f1722aa165c61a83571add104614d9311052d02de0c4808d00c602dc2089309017e1bc43fa86d925ce3d7c7718219251a188c8a1863b1eb64a147b452e7811a018c917c0bf0de61fdc38980052481104600384111dfe3c0a208c189016e3c6c002808d00c6198c32b82c3017e1bc43fa873d261e471c76d84110c5e47ae1768329173910460468063017e1bcc3fb8771000a18a431180c7251a115400991ea831307140dd92df25cd02de05b93091e3600140468063017e1bcc3fb87130312490477141898dea1f9439486f10fea1cf403191cd24d60c442c4858f0c4618bc31d82ed173a3da205bc3cd1e36001404680630d4a02dc9178f03038a02fc98186f307d20f8c3fb8f151e0a) (q (ReplayFast.packedGroup 6 0x3a2c06f8445017e1bd43f28761253a0e141c78d651cfd02f6352800322da001403180bd016202ec009929d0e9a0e141c78ec7093a39fc7408ea5007e4bfa05ececf0d4a000c8b6809907ee001400380bd244e3a0477580df1d8e066c07e8750817b000c3528099000e02f40c5c19b0062104a05ececf00fe0fdc00280631d1639dc739833b088a037c94e838f1cfe0f8c69d92890016097203fc6a522da0014003806323fa4a74018838f235639fc73b8e811ce639d401f83e301be01ec36c87f50e4a49ac2c4858f0c4618ec7444003800a4ac403f800325b60fec76382d300fe000c96d83fb0d4a0254003819b01fa1cc4763800525621c2c761819300c601cc05e91bf1f06398471c8f09007605540479205017e4c0430c8f9922820e044ea849b06ee05f450040bd80fe000c96d83fb0d4a0254003819b01fa1cc4763800525621c2c761806300e6024414680bd017e3adc21f844107fe39047d881552282126c1c08eb102fa0ddc4fa40bd800a4ac496d828d00c61bc43fa86d9017a17ac0c58e26817b1bc43fa86d900c6062c7204003832601fc00286a522d614a476383dd00fe064c8b585290d4a0254003819b01fa1cc4763877100fe45ac0c985291d8e198c32b83310a3a000c2208f5680074a1c04886a5012a001c0cd80fd01de1cc47638063017e1bc437a87f50fca1b6438482ed0512000c6d98e4b017a3892001c09100c602fc37a87e50e521bc43fa873d0dca0a7400292b105d247243028b9d193a097c1fe8003042a0c4c0508e49055e379a144c0631ca238ac1448edc8a3b1a9404a8007033603f40778ec70a3a1af2294c0051d160fec73b8e831d0239cc04884410a52072400984ab1c8514a606f8097000a4ac403180bf0de21bd437b87f50fca1f3c36c873d0e521e842948e430626187c12d860504262b2a294c0df012e001400384ab1d0e1acc294802f01f60a6414d8e1b053a031c3e682e502a2057c0b183711cde3634742452980e2025c00280630a520d5403b8e71006e00fc10e8035071a39fa294c005000e12ac743807100c605440a783110942096c2948e850006133403d471386ee07b2146c28d1cd91c2e7948efb0bd63ce20c9c2850d4a001c32b8ec7079a19840c9921b0a65064e0c98285800a39e203fc005000e1a9403f828500de0b6c39b8e81012a066c06980fd11750a1603f80050d4a1c4c763828507bb07240df801322823912142c07f0e26025476380070e621a940cd802301fa272416b80ef1d9e018c14283dd1db6392c7128eed011e055409c870b0f9e1bdc3ae80be87bb1a94003807f0e26025476387310336008c07e80311d9e23fc1ee875091ff1a94003828500fe1c4c04a8ec70e62066c01180fd13920b5c0778ecf00c6162447f926b011e0864396928d0f461c343ae8e6114530c4c09f475d8cc6195c198800525621a941ff92c703c50a1603f8713012a3b1c00387310d4a066c01180fd13920b5c76780630eba3b6c6d98e4b1c4a3bd40478155050a48a23aec07f0e26025476380070e621a940cd802301fa272416b80311d9e23fc3a883dd0eba086404780630b124a34935843f0e5a399c71d87a30626055492549c9800e254e45d80d28ea3397c3a88e3691771aa445d48ff9c4e1d4472647139d9e001473b8e831d0239cc06f87130956126c7218e8503924742389c005000e3bfc73a8219012239dc06f806300263a1c8eb928d1edd01fe00386a90d4a01fc04a819b004603f438982db01a622ee076889b81ce06da389c3cd00fe3b1c3a687310d4a0254003819b01fa3b3c92782d70e261dc6776875d9cc238e43a8c31302aa47ca3a6c005000e1a9432b8661039206fc0098e450a66151e2a384b68e63037406f925f1f391c4e1c5843d01223b3c3528095000e066c07e80ef1d8e018c05f86f10de61bd43fa87f70fca1b6435f87090e521c4c3988e4b243a3892398c6a5012a001c0cd80fd01de3b1c0318219002a00ec70c831323991c4e3528095000e066c07e8ec71c4e39343898eda80ff00143528e771d060b0c048807f05b618b42c485a11d123dc40df8013228239ba03fc38b087a001473b80df000e1a94398853300fe1514742407f8d4a001403183e707a21d743fa86d9228201fc0b28e6e8e630014739924f05ae39d410c843d01220b0c06f806300263a1c3a88c9d0e623a22399d30913923bea389c1550f991b762098f608d97104c740803103351af60318e6d1e2e3be40e4831323be0bb228ec6a5012a001c0cd80fd01de3b1c00292b100c6024422085eb1db6389c7268155062604dc38587cf0dee02fc06e80d71d26067c6fa43fb800a4712176c0631cda39041448ef885a707247368e61051b17ac726428986263ad20c9cec71d5d062e01d80bd82aa01da05bd20b0db1004e0e481cd1cce3b1c7434005800e004c06a80051f3a024c107807585ba46f2002c01301be037400280b700ea1b7497e8f3080eb001400980df016e03743528f9d0dba3c7c79c8efb01263cc416986b31dba4c346ba8f27017a450c6b78f230b1a181479a8d770bc633b46b4807507da0ea45148f2d09b634f205ec6a50026037c78f80b71e72037436e8f310d6600147ce80931df60b4c74b80d50cbe195c2da85dd08b21154676854f086a3cb41f68f22816f004c06f80051e3e0bb4003801301be) (ReplayFast.packedGroup 6 0xb7c7258065247a181c19a8c0086b33be416fc06723910b4e331865706623b74978837506b902f6331865706620e04767829305a63a447498eb11c8a0c4c05e42d383c60714046837701c24abc1ff828d00ca02fc37b87cf0ea60b4c2f583f91db50b4e0e28ef91e2e0c4c1ac42938e164b749764285850a0b4a003c381000a3b3c0e2808d00061a940038dd31dda3ca47cf8ea700ce0ddc07081911f324a7c29982df0e3e1f3c37b8743017e183c7a141918006374c0358ea7038a02343549301017e1bc43fa8719252206cc0f680e30525001e002800703220a1494f835b1d350fe6189835d866a2dfa1adcecf038a023400186a506ee03841ad8ef91b6e1b1429982df0e3e1f3c37b80bf00ca49cc2558e4a86b703841bb81c5011a1a94033835d088202fc37887f50e320d6c16f853286b7071404680e100ce110405f86f50fca1d84001835b1b5212ac9328dce86bb019c0708377038a023400186a51bc614cc16f871d0e3e1f943e787090dee02fc21e926f01ea28a216fc53501c6013403581f30527054404342858702001494f82df05261484071804d050a071404680e100ce3b3c22080bf0de21fd439e871906ee01ac043815103e63d0c29a862f08b10a161428fb085bf000c3528de31b5e45246ed83770d663282149c2851d55064676781c500061a946df8edd1d2e064479c8067050a3cc4149804d01c614cc0c982df06ba12ac72892f101ea4c1a1aec6570cc23c9c25b859724d249d412e42df812e084c10a8299055e3aea12ec06704b90a4e03381c5011a37e406c80bf0dea1f943b0835b24ce394212fc0970d4e483c14b40078702001416f825f051201ac94f8093000d0a260018de31b7636bc2f583392559097e76786630cae1c2c76e8efb25ba3ce44668c6117f61acc1a983f9254e3cc43fb83310e4e12ac8ab8f26800b001404b82d705360874316862900ff177413c400781c6034a002c1c5000a03443168589000e3bb4784825f03a201fc730425f9e1208640338f291d4e0ddc0709314800f0014068862d0cae198414981d103aa0a2412f8acd000d097e0e885891d9e3b6c726806701ea0c4c1ae825e8513104c144851c8527001406886290c5e18b42c480c5019a3b3c0e2808d0cc6195c1c082ed03be0cc40f1929f0a520ce4295804d010e054430f82931d22164c72583771e8601945fd874507fe4752149c339038a0234033821924d61cb439487a30fca1be439a829307fe02fc07092ef1c89187e76781c51dba3944978806724d647d4969452b800636dc6df8daf1b520ddc1898b7e8a53077c7678efb1db63a4c726806706ee0384189931287bb1a9c15b80031b760f746df4521850a3bd2002c0051e8d0fee0358086832701ac0c9435f9e123ca435388a6800b0fec1af86a522820012144c3391d9e071404686a50d4e0adc14482a301b629cc4198a7b09da0ffc77a80bf04321ce228ec6a522820b4a209c2851e210fee76781c5011a1a941c083fb1db63b74748833906ee03844548bfb17e60ffc27680bf1dea1bc429987f50a6a1c640f843fb87023b3c0e2808d0d4a019c1768533253e0fec19c82191e3614742098e9b00ce0ddc0708bfb07fa0ffc5f784490f3e188a28ec54500061a946d78dd71ace0ddc5fd8bf307fa0ffc5f7835b086a36a46e58bed09560f7c6e743fb8d4a14cc2a2853507023b3c0018dbb1df63a4c786837701c2104c1fd8bfb07fa0ffc5f78f7b086a3c1c78283df17d9104e02686630cae078c1988149227d0fee0e2808d0cc6195c0f8871f0f9e1bdc05f83ff1f5a4aa4255833087bb000c6d7852b1b490cee37b80be85db00141af42d3850a3cc2144ce11050b13b41af419389be021a0c5c5eb25d901fe18980f5059a019c10c807e83131a945c78b8707fa2e0a05ec3391f2902e694c80a080ff2f3413040139dc20c4c72a40078cc6195c19880030d4a36dc6d48dc722924c72002c4ed1e9d000e00280bd0005001600386a5000a02640c5807f000b0014001820f0006001c763860305ba0dac1b786cd06e20c4492886a5012a001c0cd80ef1d8e004c05c8ed503963aaa05cce450382399a002c013016202e40018005000e018c7398e770312025c8e982d505360a741b5836f0426485a0c4c005002602c405c8003000e0fec0c48e748027000c003801303263dd442d41938026026400386a50316004c03fc003000a39cc73b82c100fe083a009c003002602f600382d906d601bc142809507060814069401380261cc406f80051ced004e00180070cc6195c00982bd06de0a14763832c8027000c10786a500260254003819b0046000c91282dd12a5004e00180051cee3a0c7398013087e11049288e868027001474180910006001c03180bf236a1bd41fd8e750fca0b74394852106dd000e00280070d4a000c73d8095033600c436e800500064ad473d86a5012a001c0cd80fd1c620554398927d256202440098ee325b63c0c39985eb1eae02f498581cb037a3a747b240bd887a1cdc7af4013800a000c95a8013039606f496f8f648027000c00292b51cf61a9404a8007033603f471881550e621f3436c87f50e0a03bc03181388007001400386a5000645b405e92db0e663dd40c981bf002614cc3a68ec70a9239ba0c9c6a522da026400280070d961a9404c8007031600140318e772466))))) (q (q (q (ReplayFast.packedGroup 6 0x1cae3959161027d0cbe1a08110852711641498454864f0c9c32e832e8ef7022c92440b9811602e23bbc06719391dc602783fa88230b04208476f837a48aa259c4b309691db628d91da8ed70b0c7a147618122470203ac1d300e91d7604592d686b306f41ac475b837a47a23acc08b1f191d56163894880f7018c03d407780c601da03ec06300f901e60318078831b02340c6425b80ce096a050c08b01410a3e047828e831f02340c743d580d20f521e9c06907a50276045809c880b024420243d180d20f421ecc06907b10f5e03483d684c3019c130413f80ca04fa09cc065027104ee032813a827b019409e413780ca04da201c0910805027e045809e880f02442034291811e0a423a9c7ed0fc51d463f6876a8e971fb43a5474d8fda1eda3a2c7f90ef51b0e3f286c28e7b1f943c647238fca1c8a380c7e50e011ce63fa92628e6f1fd43b747338f621eba398c7b10f351cb63d887888e531ec43bf47258fb61f22390c7db0f811c7e3ed877c8e231f6c3b6470b8fb61ee2325c7fd0c951c263fe87c28e0b1ff43de46f98eaa1e9237bc7550f211bd63aa875a8de71e8c3e846f18f9e1e3a373c7cf0e3d1afe3fb86be8dbb1fdc3ac46c78fee1c82325c7df0c95005636380148d871b0c00a46bf8d7e00521adc0dd00c60d6a365c2d50535089e34282268d93025c8bd46c58cda456a360c0eb08b11af6076914e815f024c05745818cde1602186c6730619103604c840c84db01bc136429b812e0a6a14ac09705290a5e04b82968533025c14c448f8ce2123a280c6a50a01140e35285028a0b1a9428244ff8d4a13fa0a7c06d029d15fe337857e8b0f19bc2c345838cde160a2c2c66f0b0912563388494892319c4248448d8ce21232249c67109250c2e339830a861f19cc187469d8cda1a72350c66d0d411a6e341869a8c9f014c8ac461f80de447230cc0031bb5183e0018dd68b27000c6e9452b8006373a294c0031b9514860018dbe8a3b000c6dd4413800636da200c0031b510ffe0018da687f3000c6d543dd8006371a1afc2dd01a50d762fe86b086b74b6403b42ed83a201b40b391f885bf10d422a429388724532146c06d03a205b40a74289858603841bb82e484bf013403591b283c7153c22c419b81da11620c4c53308d2141205fc0ed08a9021e3aa877680271fd438840059e8e3cf400286571d8e004c1ad86a5012a073c0cd801b0cc20b7a009cf3d000a02f404881870cc6195c763832b25620df40f183ff00264b6c1378733010e1ccc78d8e9b03920194070837724624722043c0911d8e3914728835d06ee0a32009c005030e198c32b8ec706564ac41be81e307fe02f40488095010e004c767825f04ea062406880c503720a2478d82931d3648340708377239202fc5bf86f5050e1f94713870906b10a4e149800485133b1c7228e5101c24afa0c4cec7030e4ac40c48289012a1aa432786a50cc6197c353819b005e03f40db830b015a095421a857e850b022c06d82ab0086027212fc3811d8e021c3318657066202440c392b11d9e078c1ff840107fa0d740e483dd01a2097c74b8e911d1e0c4c959926d0e5a1e8c37c86c9017e036c98280f105d9097e0e48ecf1d8e021c12f81a106bd097e142825f07f20ddc4be91c887f337e475d8efb054e010c05c43dd9d8e021c767835d012a1a940cd80ef01fa0f747488e8f1c3a0c4c10a804704b60054960872c87bb1a9404a819b01fa07247678ec7010e0d7e1af80e106ee02fc8e486f1053a1fd4943871903da054c710829f1c4d0d7e0438edd1c563aec978821523ee0d621aecec71c8a394472481bf01c20ddc8e4829d053e4a1c726435b812206740cf8ec700061a946df8da91cb636946d382c300ca0724020835b013a1b9c3fb86f3017e10fc8a08dda86b7000c14e82a3250e36ea146d2db00d223cc72f873705190d660788153026d0bb6023801485bf450455d42d38062006c1e341898312078a149c65705123b1c33080fd2356076c1fd817709690a2602786a9257906261fe8e5503120c4c770418983122e62043c06500ce392a002ce791e7a021c00292db0d4a1a9c14480bd04de0ad47a3914106721a9478d8f4f09da29cc14f8ebe85134b84002419183a2034a05ec0031b85021e79e8381000a4b6c00186a7017a374c7948ea71e120d7c1bb833918022fec0438f9f0c0e184c5fe8bf90bba18fa043c04d00de1cdc04340bd8702001496d86630cae1a9c0c8828901d60b4c13782b525260cac14980bd1d623b6414f8e6a8283050408542d3838a0e0496d873324661a9c77d8f171d261104070837704e609bc31f8f150c6223e43604289800a0e040c8806f0e6e4a44043428581c203646fc408781d6021c07586a90cae19840d8929302ee12da0c8d2db00061a946dd8dbf1b5e0f7419c828906ee0b6c39b8bfb17e618a46e783fd0c762fbc6ef843517da0f846e54005800a39e20c5c053227d00160028f3c800f0b5c31640058d4a00148a08006831306241a88bc0817b0ce40c5400785da3d1a002c0051d9e071404686630cae0e0400380c901a202f47768f291f3e3a9c033837701c206447cc81df06623984957831316fe2eac19c86190c0e3c2498d923c817b001c06880c90702001414281df017a0a5c74d829d0cc6195c19881e31d9e071404682d306ee038495783ff06b2) (q (ReplayFast.packedGroup 6 0x33fa3fdc7fb0fcd3bfe2e685731df744bc3494ee380da3b8a77cc51309ae371e2308dc69deb155c2b84ef19bae17ba776c6351dd71b443f74ee795c60d145d249ad868a26b2771c07109711ee62f587b89dbb13b42014edb80b604ca76cc5af04d93b562f584049d9f15242294ecb8f6e1ba2761d2d501391f4602487d09d77025c16a80d29d6f0fb423b84d28dff0fb423b80790dfe044a75ac06524013ac60e1879b0e2a0632757c05f00693aae2b08ea78d1619aa752c2bf042e0a7c14743d3888a162c1e94ea1a48e0ba274ec1d905aa0d9274dc5390f521eac3c187eb090211ec1f086430d213a5e39888030f321c9430385ed0c821ad2749c4d707853a46143860721913a3e1ab91a49d13146405681b69d0f448c35a4e85868a2c0273fcb0106922a0273dc34914e939e610683829cef15542b747058b3a1c143d94e718a76398639988029bc7144c2a84ddf84820c224c4c1210615261e094830a9303143c358496d8a1e12324adc6772575251e23485009243181c35b420792da24844a3820712b6262428f84bd0122023427a87951cb5081e10384dd130d248628686a5040e261c33689211bbe2602490c50d0d4a081c4c3866d0d6239846fc8de3124139864c48091011e1de43848e609cdf0e548ae4e6d891a196c8c14e6b8bf6114220dc3a70835397e2b68e458e9a1f1a1e5c6a50d610f061e0801f0795106e20d8e5f1b9538c621583ca9c2f039c0574e1580b210ac6f3c38f0785376e333858492db081c4c389358d0a460a464c51f0a7521562848463091d081e10387e91191081e103896d0f8a379a410c7830f6a15b43228478840f208446487e90f2a081c4ad8e17126a248442a87c51bb6384633786b090ab023404886a510aa251c1dc8e10926b23243f487c5126a376e4c48091011e17dc7308980926b23243f48795040e256c70b87450cde2084048808b083e0e8442a86b09223093c1864855811a024433086a509263852103c8c90fd21e543a28821040e24d4722885512420e944884855812223243f48795011a20843a28207126a36fc4a384c10fe21ccc2858ddb10aa02b47184e45812223243f4879510421d14103893509821f143c1808f1c8a11e2103c989011a0244045820709ea251c284849307420ee420d8920919324444c486771192256c26586949ccf0524732c68d09753956346832a9c0f11842484dcf84920c3a464c9890cee2444464869492ff19942c0857f00be0e441e148c9904212f426289350a1e221e230848e9043381c4438947021a04bc09089351042132472548878122022c443897f130217dc6e785f90bf625b43e5892110aa1ca473248879caa256c46485070d4a0d044438ded8ce61ac24bfc9890122023c4bf86070be21f143ea86330b9a37b2732c41f06920eac443812f126939864bf85f18c0e17c272ac10d1caa24d42608091011e39843f487830f8a11ec722c6451c8939864c48e55126a13048c94e5f8e121de272dc7a90a71395e346814909b612d272ac12f1c0d39462af803489eb147c27a4207811a024422d8463040d392e04680911b7e1174724d18f0f2d39162f9897e9c871fa434a435d8cde0d72720c1eb0a8138ee09684929c73157c2ae80349c6f130423d810d1c6306dc715c1e50a81389e23184fe9c4b024404785f0840f13dc4a341f9840e07e40694ddf9bbe1ac2710c12f06193876091848e9c371f2c394841c9c33109c3584e17811a0244283850f1c2b251c708cdbf1269381e44383411191377e2fd8dde9c03087414a4df98122022c20e4ded92da17fc6ef4de792fe372e048808f1b95378e3008ddf90aa376e1a188c89baf1fac3e34dd3889e034a6e7c091011e17dc4b6897f1b97155c2f94dc7825e123a6e1c2f106ae0cf26dfc45d09ed36ee16a928e9b6f019c3b2927923ba49fc005825c9b670244220873885d714648bf82ea9b5f142c28247bf8f7e1672454c1ed115202726d5c0b700f536a691686e49b4f144c0db4da58c0210ea6c6c09d115207ba6bbc49909fd35d61bb81bf06b535ce23485070a5a13fa6b8c14f093a06123dcc29f042e1ee26b4c54b0d61359601c809e9a7b169c2d5866a9a7715943354c9d8a2a19c43584c358a2e1ac21cbc399072e19aa5e6c39307852f060d586b0973b11842464acd86060442565c2f306112aee03c8ab9a5aa027a55bc1df029d064603681909453035c01c807693ab0b2c93f49c9886e1ac24bec5f90d61254e19c81c5031925262fd82b891ff07841af48f9870e0f42466c1dd00da0d7a45dc1ef013e22a630a871a914f0e4c1e3485b864a0c7433548338e021ba23fec7f708b11e7e070804105461e7a3fcd22d0f81005609c916100290a4e3fb80e505251fde31e86b08f5f1ebc36c47f5871a0f0a3f6c03307891f9633686b08fc71ce490447df85ba18aa3edc11b046e00d21d1c3a302251f4623b811285630ac435847cf8a2a1ac23e6c05107f51f260ee87c381f6053a3e0c1c301ea04e23dec04101391ee615f8ab9051d1e4e3c984f08f6f252c03b47b1871a0f123d7d22d0eb51e960738435015d1e8e2bd87a1871a0f1a3cfc09d25860a3a3cdd24502711e468f8807687270e4c1c8866a8f1f1ccc29c478d8266145c0d9478981b6010c155877a8eff03b4229477d81b60b0402182150556096c39386150139) (ReplayFast.packedGroup 6 0x4772934d249018601c49348f4921da0f8c229921b23f2438a934c0712492033406183e707da43bc8708453084610c40ce8188a4cf499c1f883e721e1499e87683e921f9477692491e500e213a424486711393485c9324487a3ca01b42438151099a47cc1f189c909d2122482b815920f1272682d815920fd121e8f280c300e201bc036806b090e060c41284cb21da416c852907f07c60fa40de845908a6037487190fd0c76108c87f90d321ea11142cb838b23ba0f62243d24923ca030c03889c909d219c424484870ffa499693283ef07c643c2932d0e107d2439a4e4c4db24c60fa41f192490186114c90d89c9018611641f483e300de01ac013801724ca0f1c2f1827ea4cb01bc0368061213e439c82b907923c603740de90e921a201dc22282cf0b2e252c93f800da3ba00341ec49c9807200f49328f3f13924042932c027002e0f1c21a901b0af63ff2931d2492436030c22980711e8244ca92fc7f704fd496e01c8ecb9d96027a92ac5e30789494e8bf8696a3d7175434491eaa4a319dc35a51db842a476a8e5c027002e17e42fb83c48807472c201524f8716100a901c1c32405492e28486b0a493033403586a50a661862419c09f1066044a921c5f9081949061608fcca473142c6f6522b80da01ac9154579804e005c2bc83c6a46f043c24052358d0a48c27f9c07100d63fcc2cb8fe6a46301c40368461096d489e913806d00d63f5c0ad8fbca45748749158fb700da01ac917c1531f7948ae036921d244f01ac7e0521da43a05640af9020a43b40940aa904a8e571cac130521b818611642fc8452a42f030c907c459241b114c28c87f6a3cb1a148f252098f4e1ae2902c6850d394806343869c8f9f17e43e751f988621ac240dd1eb103547de28686b0a3e701c4036806b20b23f4c0ac907aa3e317fc1278ddb9bb60c228f2c69d018647928f5c07100de47a62ad85b8a3cb179c22c4e5ba23a396a8f1c0c31ee9477e3468396a3bb0b046db51db85821dda8ebc50d036d47561c383df07a1474610a91cd859e09728e3c1330a2e12328e2c2d925014706079818ea37f0b1406d927e89f713ec8d44775880a186c3798774a37b13f48b751b5839204fa8d9c44b01a5469e0d98da701fa46a28d2c39d0819463e22483c4a2ff1fa43da856ca2f719e4348516b88c2456e346866a8c8f191c1825157875245562ab856ca29f0e9c2e8856ca293074c75d4e978a3e3a5c32286430bda476435a4e978a3e3a5c27851298cee1a4288ec4bf0b9e43361d48820a18b1abc0d981b100aa02ba85cc5c50aaa15b420c87290f75379e2c0857f00be379a84bc68d0961397e2ab8e5f0bd941c617b811f061913c628f84f0a0d318142ac85eca0a7180405682b69f5b04341874fa9a1d23f741f190f29f3f3f1c84f83e321413e7684a90a30bd642aa3ebc74d0fad3e667c688309f2b024c04b85ff049e0ae27c6c093012e09041594f7184820c3a7a3c5d3116120c64188f7111b2226406580c906de3e347a388c09f1b23741bf81e50402202489b84cf0fe21ccc29d851b0a3e3e327c8d0c120360a8c86a4f719ede3dc27c6c503117d20c67c68f6f10623ca27c6c8311ee23ca27c4c2ab200d3dc606082270d0a1a747b884529f07043423d4f7f8d0a46527bdc0c108b1140e04c80950a1a140a7b8c5191ee13dde341869c9eeb18ec22c4f7181820264049802d00323dc41e3843b0c7a11627b8c0c10bc211627b7c4dd126920c61a188309ed71cb423c4e2b8bee1ac2418c8311ede211c33d8f47109e130434a87e90fe21e0c3998e2b1ed53dbe28b8093012a06d40978341105d3dae0498095036606bc286810d1e6a212a440c093012e22027b4c6af056d3d1e04980951e8d3d9628784d7110d3d861ab83689ebf155c2b74f4f8196032404c836f00093d1e289820903653d0e333830c9e73130c79ac45d08f5234604c80950a122342793c28707fa3c9c8624f298686218a793d0530626425a3c6c0930052006404a878d035d23462318504913f1abc0d948818bf60ada3f9c24105711a7e18b869f0fe521fe396847a90f7026404a887788d2141219bc03900f24b543ac42eb91a200a4064814f1e4e3ca444f8f29005203240a78f27230e23440658021012602541b2820105d622840d781b3024214341a0887b10ee220443f84c1111a026404b809507fa433419b9070923324742608918928724ac2608942913f227c475c20106fd227e79a9187012e0254450889f21720cdc83448a18126025428982030365227e45084c111d20d3444f48a191d60d344504f35812e025483690bf06724372794c0290192053c79388d11e52080449a8f31867e23f2794c0290192053c7938093012a06bc090893506822252468c0290192053c79388d1126a2362468c0290192053c46882ed021a461c45c88990126025433d81b30a1a144c45f88c108ba13048d348d1805203240a78f27230e22e40498095035e080410188ad1182024c04a81b50a32143445a88bf11a20c2c1a2886a91a3026432e918311b2234426083fd21e93c9e049809502d605bc0d747538ea62002791c68509c2460a78fc059015d3c6e0a4846122521232114c229045619aa203c43d07160f648e584069e2f165c1ec4f15812210fc39c4f0d8cfa1ada783c1d301a53c162e885cd1a0d3c0e2e385cb0b86))) (q (ReplayFast.packedGroup 6 0x6b43fb49c981160b0406d86fa88fb11f40068e8700d6153c7e0447d88fa00347e48e8706ba01c403581c1017a37047e98fd1088625741c3854b0b323fac4e48fb49fd701ac030808b01b2490437d459980d601c47e98443019e1d9c1ec85890b2e16647ee49c98d622596061843912ca1152412c07100de1a242dc45998c7618aa23ec00d00de01ac7e3400d80e201bc00690a1001a000c743807108fa16642a58f410d61166600680031f9201c49328f41242d11f623e803f001a3f24743835d019e030c038806d00c2009493290590c7a166437c81cb08aa43ac8f9907b0c02024421f80dd052a42f41639228901f0aac05046f98a9e486a23ec0711f920034870445f8ab615fa006cfc91d0e01b41f1800d08be3fac82b445f87c63f2400180711e7e2722006c3e907c60d742218fc91d0e01c4037806b00c23fb40e59265213e117c8f18fa921a2165c06f800d12b1117e22184df039612f429a84dd09ae209440786970fd21e0c23e845f08ba04e429386f90e1d3fb603690569fd705642a790789fd31bec37c85269fcb18342cd4fe380e201b4332865909753f7e30683531e193f264aa8fc91e3601ac05e86b09f933a1c0138017090a10c41e14f8787ce0f7c7e84e8786ba146c771495981be0b0439c8eb50db2000403b461980e201ac29586b089170f941f58fde890f3bac95b44038806442c1f8910e88070fb41f7911687ff0f8c1f483e722250d761ff840306ba186424383e307ce122c4ac80031f0e438a245c48b0a8644423bbc2190eed25664aa8f72890f0d74038848721d915e6214840a890f100c1ff835d0c3215e42a4800300e201b403583ed24ce43840c184871d0e11241dc89589f0f1ac478dc0c30866472c22a4e938d1a3c6a496c4330d6115e600180c300e244547c383ed07e2443488c892d0af120a63fd92b6890f009c00b84868917009c00b848b103f14441e1461987fe100c1ae861900e201bc036806b0a923f4c7e38fd70306489c1f28f6f1052209433b92b7098a1f9c407912324621ad42cb881e9d0f030c22a8017004e49522c8c2ab0b2125a67f583df1fc9259600b8e1712c317ec358452180d614824acd231246a17a24aac027002e19c433783c68c3301c40358fef1fd20f7c7f18619125b009c00b843109160f0a30cc06b00e23fa47f783df1fc60f947fa86191bb2030c2bcc7f70d6210cc22a435d880601ac1ae85451fb10d76201857906b91666061863d084e11522bcc3e300e21514877435d880615141ae4487878e0f0c2fe928686bb152c26b90e50006009c00b83c706ba0f0a201c3ff090e47944b29263080612f42bc89590b9619e434887e90f0624b41f191dd097a136c2cc492d890e15e44ac91e512ca172c0358fdb090e15e44ac926300de01ac7e3859723c63f722ccc481125915e620183ff090e15e42cc91e512a925767ed83e11fa125564b2806b12c23f6a2ccc0c300e2009c00b857924ca122422c91eb078d15e6061927a8807498c243840312aa0fa41f3859900de15e485891e312d242cc309895c92ab100c24391e512ca01ac4aa923112b2172c7498ff092ab100c931848700de01ac2df8e931f9215e42ccd23112b115e68f289650b32165c34887e71d0e25a2201d263090e47944b280c300de01ac49684c50af23f242018fe107c20ea47f889551fe61162201c48723ca259449684c500d615e47f79263004e005c1e383c3082a01bc0358fc9018611642118fed08063fce8f185d51fe62562201c06f00d63f247f884030b1e25622bcc48723ca259449684c524c60f8c1f4892d0af21a5a4b0c5cb0ba2174c4ac895523d625827dcc51517393a4e24391e512ca0ffc2688123102516ee06184528af31fa43c1848087ff01ac03885791f7240fc24385bb206e151481e83ed07fe40d271ac7f708a90ffe03580710a92150c71a83ff1d2540de24385790b7616fc03580711f72030c8f2896508b2114c2f185dd12aa256481b84bd07da131481a892d0862221a81bd1e512ca19e434887ef0e220fcc1d083a9125a3a6e28a881b88c2124a2ddc06b00e23ee481f80c320820fc481e854523ca259422c85cb0ba216ea2bcc06b07fe030c40d83e307d20f9c9368579208a40ec823854524e915e640d83e30af249b403583ff24d515e640d83e307ce15e2749c0c31b4e1fdc16f49858bb20f1a2bcd26d00d60ffc01380171eca261482190391d2615e489949859eca49b403583ff004e005c2a290370af244cc1e1481b80d63eda2ddc95923d62552243c06b0a6a121c7db8535090e01c40358fd323ca4a048f28487018601bc0358fc7103611647ed91e30b763f7240dc0c300d6121c22c8fd700de3f1c8f28027002e0f842c78fd109120f1c8f589851d3624ca33ac8250d2a467c34b8675103e16fc2e8881aa517156c2c052898cca196425b52878046005c09992858ce644ca2ddc5970bba16ea8b4c2cd22d14a0626584bf099a24ec0918824a4fb06a43fb527b8bba1162918c689246149d6229921b23f116ee937898488070e2c21e80cd0b1214cc275840307b116de2dd86590b6d49ce28a8886a4df45d434b526d804e005c338866f078e38ca935c0c308a6486c8995249884a1fda819c0392451121e92480c300e2121c8178e2d08b2114c1f183e9205a40cc934c4310fed121e243926902ea) (q (ReplayFast.packedGroup 6 0x1d34398873322ae15b41a28845074220e438488610e5212f4271884d0ef347fc2a047298d5e39b2384c08d01221a4c34b8643097a13dc2468469109117c61a088b288374144394888f10e2106c41685f110ea17f4441888b0b9e41822f8c091011610743bc87090be2222a20dc8710122022c2ff86011106222c20d8874a0c3372c2ab87c705521d342b745f18e52223c048808f0be2225a394c09101161ca2828c0910116414444787298bf217dc44588751106372c3e5872920c2107a828d07520a221d430090aca0eb41d444185ff215b20b483fc34310d141d62e78870a0c30e9c43850519bf21ca43ee8636a08f03ec00d8031078e49cc1e250459bae1a52821c6670b710f561c383d4a0830a7c144503f85ae189a81ec1e10a6540ee1a0833f136140e62e685c7189540de1d58ef4a06b143c2474d858b9e17242e98d849a17402c68586051a21402e30686071a0934262e085cf0b9a3422781cd011e0633ea761c0391d8513ee08484fa86bf01ac071835ea00b47d409e4fa982e2097a7c7c4630a013e1e33583931e37158c01a4f1796ce0d0462846c98b3e4572111c2230d913b0e06b8ec300ed397627e853292c3144c4b0498b83ba0db24aec21b04d91c162aa8e770c1a1c124acc05307f5255633c855522fe1a4a454c5972399201628c81b684671ba439182328f5f145424946f988ba11e236bc7a90a8119d636b86b48b33010445d45438ca6193425d4061837a018219dc0d91151096621b87f68433022c0489004826f0b1439c406181c23ad2006c00d00d6018409b821902aa055c7eb4219826e150c036806b1f7a0f9c82d4137801a0434030922b00d602f42a1806d04323ef472983e3026e415a10cc00d00c2055410c806b1b8200340868061245602f42a1895d0a9e485a10cc06b00c200340aa80bd021a48ac6e0813781861be42a791f908a50186035806d043201bc7e38543001a043412c8f8712ba3f447eb8387026e1c3c8b087670cea05ec7e0880500c215142cc8fd880c301ac0368fbd037a150c4ae806f1f8e01c403091e324823ea47e6844501c20cea33ac54300d63f441c38f871fae25740378fc700e2153c8f18fa9088a3c5a09bc06b0432150c12c8f871fae030c33a854f08a6150c0358259043225747c38fd70cea153c06184591b8202f43d78fb5249204da3d7c437052519d60358219001a01b47de80f11f8206f409c41378a8601ac10c8fd5087a105400682591fa20e1c7c38fd700da3ef40378fc71b8202f403081371f821be4899425980d608640378dc1017a030c3d784310cea497c22c41378082022c07881bd1fde036437486e5248a1b0c39c8259026d19d63d78415001a01ac10c80bd1b8219d47da804100da3ef4078881f1f8206f47f7879b0dd1207e2a789588f5f003408680c3004e005c2298f65078519d678d80c3086a114c40f86b08433150c061807107d2086406b80dd0cea4994933901b210610d42a784528ceb086406e80df01ae150c1f1806b017a43448058e5d20e90866006803b00ee150c1f4800d0076033c061807100de01b403080250db618543d7926524ce42a482f86750a9e03c42298415084610d487c901b0716028410c829d052a43023d7c98b0cea255403580bd01861ebc2a7845324d211627c0c25504ed1ebe03580bd1f1d19d636c922d0db6003401d854307ce0434037806d00d601840bd88050cea41fc82d90a51f020d640de80f121ea10f41c587ae9fe706f4409c0f102711ebe7f986be8ceb01ac006810d00da05ec4aa86db0c2a150c01d83e701863c6c81a84531026105421a90370f5e146c8f291750ce940de8258fef1ff140d603580bd1ad11ebe00686d9245a03c43d790811feb072c09c47af801a03c43d74ff384b21ce24c5c6d9245a150c1f183e7001a01b4871905701e2262c2a7875b20f1262e2a183e300de427c370923b0db2485406780c300e201ac012845923c618bc7d490d10b2e0b14174898b053a0a5485d4543818601c4035852b1fe6150c7a08ff5206a49942a7920ea06b3fd47f9800d00da01c482c81550a8600ec061854f08a6105421a901301ae3b2a801c615013d3fd67f980711e82150c035852b24ce3e3e4ac92169f03009c00b8ee9884644f4771c855078539764aa81ab0525259628b881a92b3152477147b787de3db22a1c0710a8641ea30cc1c922d1150e30c81bd00da01c40e090611cba0034035852b021a1edc8a5854312ca06da3dbc06d00e23974035852b24d518667f9800d01861edc229921b1dd225647c085190c313e0608686ad036d256606184592436114c0af807100da018421a8429086e186472e8f6d1f020fbc0488f8b0c763c947c7844112b13ba6061845908a63fcc038806b0a5600340378ee91fea400c21a8437215a1fdc1f790ae9feb01b4038806f20a203c40618453082a00ec7f786e9248a1d6a3dbcff3001a057c06e803b1fea1edc38e4ff58a6a3fcc006815f01ba07ba7f9c07100d63f4a10cc08f04321afa7f7c0d9013d3fb628b88869fd701040894fc98e021c5240fc027002e143c40f4e878a2225f2419c04101b220ca4e4c57f08fb1994249435d9d3613a2006c47d018611640068fc906ba01c4037806d00d6018405e8dc11f6e3f4c7e38fbd1fa2110c4ae81cb070e478c7d48fcd0b2e0f643b389c91f6a) (ReplayFast.packedGroup 6 0xc528a2c2ed22894d4e9a98c8aa6ab19e45b84e1b9c362ca45ae84bf1689386e9aa8e1b09962c6a9aacb1f098a2cf29a9c4cb18d52f0e5e184c517654d46517934f942212fc512486f90de0d14470534d8cee19ec33c8be4a697157c11c8584a693132c4d953478ab218142f75345868e29129a1c5d30b922dba9a0c5b90b664cfe1348628a67b145c98d4fe3819a14cc7f1533b94b60d1c589533983a606c299bc5d316454cd606080c904221e32999c095012606d2998c21103654cbe0d881b501ca0842996d1e1087547be08991ef03dd38ae3378e2aa6570e3c206532986922b3a428c3fd10a14c9e2e98696a64b1e9c35a53238d9e44a287bd0f721ca105c80c52ef82464bba990c68b04d6156c2ec85b4a63f116c246531d9dda4ada98dc46109b2123298cc60d0b8e18ca27bc18709ed4c5e2ef8f768d8b177c362439d873a15fa98ac38f0815343668685cd0ba633f2686cd890ba23432989c14f09754c462fc87e4a61f180c31f52dfa5be2c52986c3fb05014c261a48a82a60f048c4e44b9d897a2e72982d2b90d294c0e8978690a603157c11c8580a5ff17dc2ad85d50afd4bf6344866aa3b703848ed52f98a12118c97bc05f00b6124a956c5f725591c8e309872323b23c3297ad17522513bee77d9154a5e70d1c52752f18e4647649754f6b8752455c3b2cf6b0f751bce3798764a5df08040db4cc987560ea466452ed897e0ea423c52e1868a4b82975c6130cfa1ad2974c3491585390e17787e11c854b9e1d58820a5c30d2454952df868e297296ed2dd068a0d2454a52dd94be0d1c58b52d98892103a96bc64d0ca216ca958d2b10f754a0e2aa8679250539462c38581077a3942969c68b06594b3e27086a2a59311a484b52c786922a2a962c34714954b0e1a38a54a5831a340a484b4a57f17448ab52bd8d0e4652953c679254d1c8e2ac86130bd908c63918230a56b0d141a48a86a567174458152b18e5a1202957c39d0ac94ab61ce838f0bc615fa954c55b0baa1602953c5c30d2547368e68b76a5430e54206529f848a0ad2484c00d12114a6e965910aa53317342e88b26a52f4a5c67784d114554a5e26584cf14154a4e2e685cf1a1d4a469488d8c9c7714541dd8e3aa5230d141a08beca51f0d04607528d801a245a470c00d11c14a1e01891e09be703446f9528183b20daa887c341221d49ee018801f026549d619f8af2a4db0cfc57c50b995ea0cfc58550b3a1660d0485c526b8cde44ca933c34524cb0d045f94c3d868230f2931c345196d32d61a28cb4a4ab0bbc182524988d600d2920c345191948d608792baa46714643f252318cfe0d4c35b522b8cf61a4a913c1f501a538de28c87e90fe21e0c3998e36a42f1164907c0ed036547fe34484b0a08b19e48229068a3fb137c25851f98982131467951f58b8e45ea8f9c4c1098a33d28f5c6650cb212c28f1c5d30d21477630685c7236147361a98ae2a3972d6428f91c58daa2c92324c64908f539263f4869289e313c422e84c11c9146fe3f4869688bf175c22f51a78f8a45fe3ea86329ab319f430686b49aa335446ac51738d0616ca6a8c60d1aa1341e30386131a0d45ae30386131aa545a6303861316d913c622e84f0a23311b43355117897612c40a184e88f0311746df878108f14456236814b1cc9444e1d488210fd1444602f83c68da71b4c240510f868a2ffa886c4c10901442e9678b10a1d7043c4f350bb80b60aea85cc34517e142ce578833f160d42c60688210a15f15048b98696a15b18146ab50758ff61a522fac5590c2617d2805d00b1a1941862ec8580a0a3181c8d8425184a216127f7c677060644c27f5c60d1e193f962f185809e0b39142b74ed9897e13046804eb1868a31e274bc67722613a4e97482ba9d1f1fa43484e8b848a0aea741c00d12053a0616b863e9ceb090c15d4e739882184c6244e6d8c0e3d8272ec6770cf62ba2437c00d10dd386e25f84c116513636581833f15d91dd622087749ae3144c8d34d678cfe3a3a4aac0d91b1924960ef8d708fb7091c3ed477b81b61dea382c5c10e09247e2e189548b3303642cc49018cfa3f92445c08b237d21d61d390b890c30374950485d89b63a4a3cfc2bf0f3d216607587708823037c208435f81260d7a407c0f31fd5100e021880e87ff0ffc20148518c0e3a5a426c67122d520e62e18f048edb03d4758476b826a1db23b0c0e10ed51d76220876080eb03b403a475980721d72366c1db1cb914ae0208fee8a4307748e244138b8239da200c2db1db10fe61a9918c86b301941ac434f81ae1d62067c08d0d4a0244741916d1d02023c73a92db1ce647f4745865f0cae20e2013c025019e0a6c01180cd235648cc036806b08020fe407a80710a56009c35291e10b2610f4290806f08260b040e180050d9a359c1a7836e89f7076c27d48498242466a422c05704a921062ee915c907b0b5c06948398b2e16f410347c7868a0d0445545f1883617c41a088ce8e530d041a488348e130d2441e45f186820d242f885ff106917c61a085f10122022c04787091c3617ca384c557118917c62f885ff0bfa1ca22f8c5f1123e18041a488508be317c438487c70bf21f2e1a4885c8f8f1c24394c34910811c262fd8601124917c62f883490e1218044804709907a17c61a485cf0d5e17c430088591b96155c3e387cb0fd6)))) (q (q (ReplayFast.packedGroup 6 0x147c9bb537f8d1a4dfa27dc123040613942a881af09f6123a89cc2532271512e73786cd0971421e0db81b30236421aa24c2f31d55511e2678d18948f0cfc523522f8a5a251a90ed21d1f8248bc7db5445881e001288cd1930fce448c88c835106824674529851f14a144661a28a46a16b1a2488c5087812a00d27c4d0b51f12421a9f1d0bf21a60a8c80b533181820324998504d813241327f1c5f712fe425c9f14bd38cca19642af8bd309760bac7f15443a55a4782a20c35306a22982a1fc625000950f60908210a7b706649ed515b88d2456a966c6b1259a06ca84bd2ad08192f4e5e99096a8770314229543988a6501431f543786960da2a1ac33f150150ce10e8298a863075c081814ea83307648d4480b9f76202a912c027036606dc04a91fb01fa489402e8005209b0e3c01a5027a04e30242628c26a04f1304a0c5023881615741c785849f870d241a08a749f7f0d0c1a08a5e9f773efc8138fbb02b2408a7dfcfc31f7e057c8264fc382a605547e14e739ce60d041a18a52a85f0d5c602542d8bd60a3aa15d15d096d47ee019802f23f650a694e8004a84f0e6c2054bc39786132ca114be38d7246345f154158892385a88bd41515a12fae633834d17d53f8e32c8665222e3f8a93bc0d122ba49da7f3c3e11fcd3f8e7f18034a84b14342388199081a14120cbc1970a01508e5d78bb309822eea34fc6770d3e464a600c343068e300289cd1392812508a5d4c68b280219aa5c9cb931751508e08d830aa8430d445c04775a1fe43f485f90ed21ea0e2c2c585eb0ee9507e07881bd1d6950761c69408a83730041438cc0a833132c6025417818e03141b554159b3e0a1c63354138d1a4462a08c5810cce0c22a07c5810cce15742af830d281b046c01a540b953a130454c5385a70a076c0cc8532a8130bd417b8034a6a30edc9a8540185f250023d2c0590f49501e5538abd097e2ad23b6c4a3093219aa19cc3390ed95016063862ca80711a49f1540185f600d29ffd3d50c7e45dc00253fba7f628142678cd2a7f713242608a08a24f19dc89353858312034431646758cee19d29a8c12f27f52ea65ff835717514bce9799351270a35129fecc0106822c5a9fdd071061a0bd401a4e739ce6310a9fcc12f061d4fde346846d05f619aa9f8c517223e00d408e848e83eb06dc0da81f523514fbe9f88d47a7de351a9fac149064d4fce7eb8ec3202d399e090830e97a7399c2744bcb97a62f2a655c4c1170932569a98c79192a12fc6555353a6a613142608c6ea7e3345c6b184bf1b014fbe26284c119f12f8e33e8be297270d4c1a88b92a7db053473253eb8a261f9207fc0ff020219aa913c1ff244d4fa60e9836aa7cf06d476d93e5836605d40da4da58a3236929f1c50d09fd4dde5f68bf317de4ddc5f853e1842206ba585c3511fd52c0e5858b0316122c1458393df8a3e4dda9eec0a303654f6e2388500a7b314bc0a684baa6ab1a4c95b9354a7af091415c53d58a261ac29e9c60722f14f464db8a2189a22c6a4d0ca21098a13244d04a21953213444d14a0d944213142648a0c944333642688a20a77b00a49de53cf8d1216d255bc4b7156e12c28a7c557229d4f362e68aa4a7930a0c9e453cb85563b0a9e4c3f70be54f1e06380c506d94ece9d98b78a78b155c2f653c384fe1f3413c53c18b8a36629dfc34915454e4e9a68690a6774cec9c94ccd875633329dec01902664cca8bfc7b522fd3e0e3c18f82999b0ea46664cc787560ea466342a98b82181415453bb8a2e123a8f3c60b23cd4ee626789b2a76f08041c153b58c0e173c8bc53b38b9e2ca278dc6890cd6158e2b08f1a84cb158c132531f87424c7a7c3c6891f0d4e8e30393a2a7631f9c3f891230e66467429d834b03ca0e0283ac67720e94ebe25e8886a75b08dc1238034883f026c20f53ab8d1a468281bc3ab256240da9d4c46b1d554e9e1a28adea74b174463753a38b9a0aa29d0c7370dc90aa615487d50f6a1f147af82a5272944be89786969c8719ec721539f8d2244be8978f5e94cf0d1c533539d874e2c7a3c9c7930f65396e25f8e5a8e9b1d343d5539b89b2221a738ce710d714e662df8f76a623146498851d986922b1a35dd39523b21aea782c12f061518d6116830c8553155c31a82a105523c149ca533b868a4cea2b8c3a10ae14e4e9c98b12a72f0d145b453958aae17ba9c9c34915214e462e7911d22fd4e3e00e802f02654c261a48a9ea58b4b1498452c789b21a6a961d2c7068a4b0a963d2c716194c269848b02a58b0d14962538d821a12029c5ca8506922c129c4c53309694e1e02a8132a24f449c34a5385899a3372834c3f720d14e0e2638b1e88af03b422b53818492160a9bfc46b0cd54c76303931ca6fb47b43af537b868e2a729bcc12b04a60c329bbc3a5097e4dd68c586f88fbb1ccc3ee537380b206d29b8c60724614dbe32e869ca6db179434e536b821e3ce2132c2650b714da62ad8582a6cf17dc95453658bee161a23cc45d07fa12fc1d2847908321c7c3c35363874a1be2072c1b1036a039405753618c0e18ca9afc01d00660f0a9aec05304f53a9e337855b1d4d4d662f1824b0b0d4bce9ac9350a5c3130426284c914113bc67788692a5bf4b8496f52b5a56a4bcc583535b86922a9a9acc4c3098e33da6a3cd470996337a5e9cbd3097e2eea9abc2ef0cf6) (q (ReplayFast.packedGroup 6 0x9dc13f85e304a93e3e2848f8ea06340c41984e1d8a2e3872818c34b20e93fce26592b9233d3fc626093049dd73bac3494fe79f8e165c7e94fe58f6a1f1473b8fe3a72a08b414182b49fc317ec31f447d8bfe11f42c24fbb84520a6a382c67d0e093e1e0a98ff295c71a145714da5815a36921afc1e106bd100e06d84028f7b03643de4e838a0e48ba6d7c50d27b51e6e0ab879a9a8302349014bf3889210325e9c05123212f360b5943095c71374350490b971e0d04571486f9e921ac2405c2f706151fee11685728eeb17dc7f2471789ca40d2281d1f919b2132c6a043afa0623f5c0aa905a832b1fec89441898a3e46320a1c0c70c5103460688628804717dc2f180230492504203ac09501264cc2011c5f70906008c0568e8a8047120c22484830fea14642fb85e3260201d401183b90b5a15fc3328493023a03344378034819b024c04c843a8047050c24180750fea13a40c4802300d601b406180cd02660844741928d001a4b8440541898286120c03a87f50a3210542fb85e32602159c0c492ff0afe157414c915d075e0652257c095013214121d7c4e910f64a2401a80fb0296040c07783671796438c87e90bf21da41b481890dd070e0f844a98049075d06562fb84830a32062497f85e30afe15740a187f5265a02940ca43af875e1bd438b42c987fe3f847f38ff0832b4c042bf855d265a024c01a915d0cb219942c384e924ee12bc4ae93c28313050c274848300ea1fd42fb85e326020ed40c481950ab615dc164915d095f052c94442c98592031c9864339829650aa164c26d04f106560a18195090614642fb85e326021fd403a83b5031211c40cc84230a0907d60a5832c832b120c03a8bcb0bee178c9808299032a160424187f500ea050c1da818909d219bc0fa846d0d120b240828502859311b48f084b5271240f406281d5000a1f3407f8fbb20da42fc82d833921b907d62fb85e326020a640ca84830fea01d40a183b5031203bc27484150cde11b416480fb029604140fa8367000a43d483690bf21ba19ac4a984ad095e1c5c87d90ed010e10fc276924e859311b407782c90d1a50aa164c5f70bc64c0414c862f06ce41b485f905b21ba0b244a98715248a46d418990a504da510c8ae82db0ee921dea009412832b120c03a8bcb0bee178c980829909061fd403a8143076a062428c84150c5e0652281cf4b0cd506560848103032a13a49c486570d1a1a241b3944b217e4374164850322ba4e143ba4503a2ba12e20c4c035198a025404980c101924f820a1c4830a32178c2fb814307724c1a0a1c48300ea21bc24187f50a3217dc2f19301028615fc332865f0cce15744858877006a025404c80c90312140a485c5f70bc6050c2bf855d0cce199498084830fea14649968093006a0454a2785f70bc615fc3fa81950aba4bfc8ae853317a521de08a8199289d050e24181430cbe17dc93541f58a32242a0a1c4830bee178c980829900ea14642c08143012a026443b8093005205449f381f5036645940498bcb27c64fca0a1c4830fea17dc2f19301076a00d408a8519028611c40cc8daf121738540da414389061fd42fb85e326020ed401a811500ea19bc23681432886242ca008e552826042c9389280921714641b380050d611fd62fb83bd26b101d628c85e30bee19bc31f917d0d6215fc21a8423077248940028201277a01d2241c5f70bc619bc241824525521fd42c0482581c602ba2d6c55d076e15fa27dc5870b0215741e144838bee19bc2d685171216120c227941509f60fec05e93d4890717dc5e685ad25fe0edc48585170bc64c0433791190906517443793f0890716b45e692ff076e156c48585f70bc64c0424188d1284a209401a4483979a39cc84b862125fe16b424484830cde17dc2f1851722320edc48593010ab6145c337945d01ca4a040028bf3020e4bf2739c5f70bc618fa5e6c5e3179a17dc33793ff27aa4ab494e4bcd8bee2f32485c5f7077e4d62406c90b0996133c406490b902e1344485497f87f609f22d6c5f70b5a4bfc2f1866f0afe1fd632f93d528711e3e90986da8b5b178c2fb866f0f1e425c31f85ad0fea45dc00293d48b5b1e3c2f185f70f4a18fc84b917112fe19bc7398cc503163a9c1b3800504fe0a0410d82db0aee0bf431685ad0cd53a9e1048da69ce71e3c2fb87a50a2619bca29478f8f1e17dc3fa8bcd8bc650e23fac5e30bee4aa42ad826b28ca092c3fa4b0383c20daa3c7cea722e217dc2f1897f0cde44641b38bcd049615dc11c886f0786379c17e802d000a2f2c7c385f70bc63a9c337911916063f8c28d92dd25be464c33a87f10f1e39ca5e6c66f0bee178c2c0865f0cce19645e680530501446622980c5040a039c9664b03a5ba4b7c581834722313a9e2fb85e312fe1aa4a3184532872030406192a90ab63a9c135946504960e34a0054658d1616e2a31c5f70bc61aa48b8897f0cde114ca1c80c101864aa4125823905fa3e1aa30c2050705517e075827e9797386c1a28c9497872f0c5e55351877e4d42a2ec5172666048c99a545b8c420a6a858c0c72161073e0e791a8a8b306dc0d980fd1db5331602e813297d72fac6625457853651560638452a8a7080c9ea8da703661a9408a941928895146235839ea89f050c085544d9d863f3a9bbc09517e746a4066803496072c0c1a08bf517e6) (ReplayFast.packedGroup 6 0xaec0568a14a92b08242a84fef814a15547f749018fce448c3f787210c9a194c4808d59079a146c2585493842a5236160825ca8df07042cc535b886a0f02928c1c91025374e92884bd0d5a5234928852d021a1ab42a4852f097a374c0bf41fd8d5a07f40f08550a5d33cfc1ef8f40a4a319c433686731db34edc5e54dd3a39e06c2117c6730cda19c470d866f280e08bc674cd4d1db235e2482c4c5120907fe6778ed919a9029605281ff0ce619b43388e1b0682409a508c6ad0cde19c43558019005a024c060887b078e4cb42294905899634fa052c0a5120a0fac994490599d207fc05284bd00da16fc356866f0ce21aac994847719aa24142e18cd724a215442978a111ba5494635581fd24a133a60ff867119d24fec0ff8ce9292602942df84bd021a19bc338935b08ee281466a816102c6170c66b92e91b4e097c6d652e980da1aac974535b814a4ca6337867108924c261e08f3e99d319bc338889b898a528a0ffc0a5097a01b42df866f0cda19c4355949303fe0f941f883eb11364bcc227844907823db46e483fb04be007c8ae8ce925d35264928d48f0c7d33a60868da69137226c674522780a61e82674d493097a043467480831e823ac679f8cf58cde19c43d04ce980da1aaca4a8dc91b9a450c0698a118c4218fa44dc66f0ce202146e4844d07811cc6255817e83ff524c086866d0ce219cc66e8b2908ee043c50881ff0e62080c1c18eb083ff1ab40ff889a8e6319b433884bd00da1aac398922708a618fc16b905318260d0ca034731897a01b4326866d0ce21aac32984b1096a4b040a38bbb01a618fc31082dd27de450c7ac835718250296086866d293a1cc4674847719ea344c9288459097a1ab4337866d0ce202140ff9497036e325405180a5280e0f041708f20a44f489c06981db28dd494633686731652080c6d380e708aa10a421a8da526b533d63988ce9293a0434337866d0ce612fc67a8b671af2080c6d380e708aa10a421a8da525d133d6086866d0ce6173c5bc8d7f0406369c0738455085210d46d2932899d319bc336867129411cc633786710e62527c2e885d31a951cc6a4e84bd021a19bc3398475098a13043988cef1642080c6d380e708aa10a421a8da526111cc603685bf021a1ab432885cd107233d448a82030aa2369ca378d150a3614bc29680e7030e034c67484f304d21cc49e788030c064942a4ec66f293a529426284c9141e173450554a58cde19c4a4f94a389a2174450e549f8cde19c466a85cd19b55276337866d0ce25274a4f94a19a9a357c2e78cdca93f043ca4d549d8cde19b451a8a410b9e2842a4dc66d0ce627142638b28a933193432981d503a212d2a4bc201030952563268653028e12d40ea817ca9270434356933280db1934329806d00e212daa48c26704fd523e3109258a91b080c2a84ef18ab218142e38ef0a91718143194c358ce230d2a44c0ff0069521e4108e8e8fdb00743f6435581be0d52a42c5ff0575520e12285ff0b01520628a83b9091921de43b8034a8ff11a4a13509b85960b1c15f909aa8fb0ddc1618788a8f711843468149096d492e33886a5249551e628f9250a3df03c40de91eea51b145c9464825809a209202bc0571c2d51dea14838f0009395e2308e568f2711742ab83ab0ada0ff43c95475a57e1314981523f9eca143c26b918980ba123279cc6070bdd14f679c91890a791b1e3938ef70d8e1d0491f54738bfa161aa38c517092545e62e0860d0cfa45e2a37c6ad036151b686d858f213951ae7f58a4284cb1a2413293b1006951a665e8bf906ae2e8aa33c2d70535518e1358278a8a70e9c2b6544f8bce1a8aa25c0ed0aa13bae77586368467010c15582330805512616e862883e307c43a1c6e70e850f3e03483cf0e71510e01c809ca87310f439c543785460afc172542b807201e2a0ac0c508a94f8600d93e0a827296c9f9c34114f94f9e909871aa7c715dc9de53e180620f12377c6f50ddd4cbe0ef8532a0c34cbc0e881b08de7013c099461b8de6186a558c4470a710c662ad906080cf01940338318955f097c13b4aab8bf60ad234ec1490305120e5568ab1155e2ab4558869d152e17442418aaaa7b74ec4a0093aaa77b017c12a4aad8b7e481234ec5bf277a2ac49b78aab0d3a1a0c55685c5152d4dbe124936f06114ef69de8aad0b962a5a9ded3bd04924d9c557caaf0ba62a5a9decaab0ba22a5a9d8c56107b616e29c2c12f23354d669d891928ea719e430986b48a0b19948d285048d731d4c35c53318d4a14343f2530d8cd2197425a5307a60e269c26089a2957b2ad455e84c313554c1e26784c915651e7633994488a4f149c0c792130f394c1630685c71ec14b7e1d387d78c661f5c2b652ad987e0d5c5e752a98bfa1142946d11f091949de0fd836306f549ae1a582570651495e1248acaa4734d9c2f1863f0c5a0b6c13c522f86960df27f5cfeb09de104a901d3170bca48048fcc61f04f13f8e2ab870b0e4a3f8c2b751b58c0e50dc1c051a78d4a48e22f6d1a70bd9467e1a28e1aa31b1ed43c18573060611fa8bec06324ad45de2d29142a23300ec07980dd031e1e3c03c50fb8396204a87ac44323a9425e21e838b07a141b607981bb031d2aee1f684171575416e29b81c110c11bfe01d86fe86b314ac6d48358804b03ac2a28452802f01bc0358017004a))) (q (ReplayFast.packedGroup 6 0x205e34288ac8fe731cc19f8c0c86cb379c1e040c980660f1a010c02101920d9429ec68f00450f2623092fc80430d9429e85d10fe620fc1a4881706ca14f42e880210b7e0f24472887311a23e641c1826b02e609fa40bc7f3067e0d1c41b44f1825e13c23f9c881019114f629e8885019222041a488528a7b231c06487f30686214a064c53d01912026135827e8a7b14f49eb8f7710bd14f69eb83650ba614f41a188b08a7b0d942e9883e89e3145c999448382424cca1e4c3651f1a24342e5896e854b0064015853c819303241b285d10ba625ca064c365122a17344864021819200841b28f4711a903260648093012a06bc1528021103a0f244488f950686217a1e4c2a5103a03241b280930052006404a85bf0ba6171c1e48133113e3e54241928b0686215a241c24905490f260978872854b008415294a10192024c04a889f10d60d0c79442a580422074a4e4021905e032401083c90fe60cfc41b4021819200841c1834711ed008600c80c9012600ac010802d105e421c28c8095035e04bc465810d06ca120c15283430906032441783650792024c04a81af021a232c09780190056008401690870a320cfc15243c98fe620ea152c019005a0f2404c80971172202445f88b5118e13241d5903707fa432c11682a5102e20da241c0190192024c0158021005a20bc84385190a2602540d7812f119604341b28483117222fc46088b507fa13c446e448380320324049802b004200b441790870a323e542898095035e04bc465810d06ca0d0c4258483109e211c1fe84f110c923468cd8f9890770e0c41d47f38126025c2fd87f290d7024c04b87f2905f03243c6481d81920bfc3c640c986ca16fc064881d105e21ac46889150b96260c2ad94830692217a468c81d10d60d944b985d1122921ae064881d105e0d942df85cd0ba6171c48689130ab6520c1a4883e905f0d9444885d310e520ae2ff8e8a903b0324440881d105e0d0c435481d91020d041a48836902f024c04b89488a7b220412a40c991a20324060853d0422144c999812f1056043440b881d0686220441d482b91a214f406480c10422144c999810d025e205c415833f06ca23c42e688fa9057234406480c10a7a08442899333025e3e54086881729562076468853d01920304108851326660434097833f102f0d9446e88b91012256c45f453d9f322b2c00c9133045a466c08688d106ca03240168209025e4e64299853d0bf20f2440e881712362464415893f132224a426790369237250c495894d206e246a40bc817125e257c48e84c9206d24661b280990126147c9ac90f71231207640e894512ae25ec411c4cf0a3e4d6229ecf99233608240979133021a265c46881e506ca24c42e68823129e258c29e8938a7333e648cd81a9273237b2498c81d128a255c29e8930a7330264a1f5133a4ae3e627c6c3650ba2170c4894f77868623524cbc365132e17344bd4f2986ca217c2e6885291fb032c06494ac91a3143443d48cb91a20084049802d0052006401581330a1a421a1b2cf2906ca00b49cc915c915b136435048998c0244ca1b2c365294e3ca21b2cf77295e032c064802b04da3e641b288fd115a232c46e889928d923f6a578f99067e2ab447e4f778b7e3ddc794d4af1f1a3ca446c54afa95e22541a088d8a0570554815489986a20d4c44c54af8b7e4b3c3c685bf295e03240608ae3042152be06580c9240252b61b7837ca7af17fc049809727ad52ae1a1883aa087197482154a9818200641fd4f319e622362a53c5bf2401529623084d7096d528e21e83d8a943231c46a85cf1161527e2a28458a93b221444885cf10e539462fe8e50a93700cc01882fc8ae3116c322857128e152662fe857e80ff09ac03f54978482399a9a7c5fb0fc94c0e9819154a5bf1744a3a52d5815a1804899921106f94aae0568601033200d495590529c2317fc70842518bfe0efc1284fef84820ad2753c5cf25bd374e1d59154869f4b541a74a2f81d21f32510c66f0cda09ac2f449a38b7a17a23bec0f1027511d63da8572814b02943378dd30efa11dc23a89a3021e28842628a0b0efa02946e9847708ea268c0878a21098a284c3be80a51ba611dc23a89a3021e288433b918d1c9128863368671269e2882512c07d016f02dc84b4a218cda28bc5108a250cde19c422483c11ef218ec7be4a258cda290c301866d0d5618fc2ee8a3b0c2628fa510c66d148619bc51a89a3148246343ea86330c0e28fa50fc42901ce11524d1d49b0ce6240626284c913651df66e9866d0ce219cc3be89b714422d123bec77d1ba619b43388901144a132c50249018cda1df433884cd099e33723bec77d0ce2374c3368d45143613449fd477d9ba60294086867112021df450f86710692268c7f78ea7068a27ca7f7c671140a19bc50e80a3015a28541e083a71ef2177422a477d9ba60294086815702c6526435681b50efa0c44a4b49019ba602947f784bd0cde19b4338949d143a28945028a270aaa4adc3f489010f6a288ca2984491429527618881630efa526612f8dc08efb3d446e08dfb04ea09cc78c8ebd0efa3b7a7f7cdd3021a1ab433686711fde28940ab81631b82097c0da9497a862394a7f7cdd3014a19bc338949709a233547f78cdea92f19c433c866f0d5628745028a270aaa4adc1a487e9134644c43da822d28a6) (q (ReplayFast.packedGroup 6 0x2dce8ce8be296d717ec15d4b638d4a456a5acc68d27b12d368e08fc9101d2d0602d9190964b03640f74b118ece1b8c03b4afb8546510a52cc053031610d43d28245078a0f041c88e1c8b23036c2c849c183b23aea446c2d71c01222606d8ea1013920de096811d0ac518d631a857290070eac26094868ed30de485746a18d4a47da2ebc60326410f2e1e5910a8a0317ec61a43cb879620dc59243cb94b20f2c5ba86a113822dcc8a28b770bae2d342349403081214642808889111a18040568e752555175e33b8afb239517261ab91dc8797172433691450a3227045b98afb16b22c941138b4107960e845888b630bfa1ac422f86a516d6188c5bb8b4d0cfa183428f85d71f610f2e4e08b730cda14641e5876907ea000c40143cb95f62d643c1911d0df22d8c5a685fd0795451657d89c108a117264e08b730b922c92588c3a107524cf45a049c195f629642fd8b2516222d0465689c1081e30d400292112283028c2294b1196223dfc5ba4b11906e14f45b185d1219a46fa4e0ca590ce24b5241bcafb16b2132c266914516e9200e8a88a588d43146c5bb86770d411a8e2fc924a8d432bec5ac91410d4227049678b750d462bec5ac8b7722ea464a35acfe10c064c92350d1410bae2bec5ac8b770d4229642fd8fe10c0620dc35a924b10062d0439984c30a711a8657d8b59162245042eb8b7722e62dd434292bd0d42473425e9208a2e707ac26792b9232545062eb91410bce2dd28a0cb250b7e2bec5ac8b7709964bd22ebd1410bae2d8a351c4cb1649175e2eb8b7516e62bec8e28b588baf2dcc5bb85d70bca2dac6ac88030e661a8c57d918516b1175e34285d722e6126c35051738ab6175c8f4917322f30b6c31451459e4627028a0cb7322822dac57d8b59164a1b545ba86c5097a136429c8b41223a1ea28a0d17916ed44ce3008c349ddb3bb4349511982a22c622e4c5c9262e2daa87bc5132929432e30691b8a18b13149b1503ba07625b257dcafb067e14945884da18bce2b8a2cdc5550b8a166a52cca5906862bea6cfc5ff253d3666a2584548193017c06482549b2f365c6cc86131b39365e303860d1b2d366e6cd8da10c0a367a819c08b00c6035c81946c7842a0aac06d80430d8d065e2988196a16f181c8bf9154a11718343bb50898a2a123258cc489163141362a7877ea07745142a84a4b8682292a806d49b072d3ffe25b80fb156d3e362f292009eef17dc2c04f47a0e6413c0ac8fc69e8709dc794c2d904d93c1e116928294ff0d0453f47e185e21f82377c045075a1bbc04f4f03a59e276276ec5cf0b9a345a581c3831605318e5bc834118c52c0e16e8b029dab06f40f74eaf82c21f42745c15f223101c6038941c929f11044a74b1980ba49ec1e3478b805e00cc9af8e51078d1cf658c83ab163513be277915489a7181c9ca40b589a61e2c39e920b0e3a0f4405d80b503dd3a161a6835718f539561f6905b1be224ba718c0f30dfd363e1f18d8e9bcf10fc76e4d8f9b56425a6c2c063058248a2684c101249132b62fd924a98b732b41a28b5e96a71a2413591a1029219a433186550cce12dc1ed8ba901062d4c13b48399072361462d85d10b96360a62dcd851b1e159c6c293c0987b05dc42c48fb8bf623ea323c7b50e8e191c2b74beb8bf639d25f2cf430b051ebe1d5856c87770eec3d74b939596016c8cd45b38ac20f6c2d94b5380b601440c0447b8c8611ea55ecc3d16a52a4e1208aca94d3180415d4a1b980e0cfc63642a7854e40347ff829f2011265e0ed91a8875f0ebc4cb902102c63ef24cbc15d02ae3eda195c65b0cd20caa3c4c2c50f111f5e2fd860108a91dde2e085550fad0b1e163877693231184a40498389b6221a488c2f7023624424bdd27106d525ce2ff858492df0e841fb8da48ff70e843fd496386862bd24afc3b328e10c662ff82450631256e16e8f06928703844a142a792b642dc153908a92b70aac151908892af10a470b801f0819253e1c48ed490733c0c41c8d091a25253602c904c929310ac78f4945853a088a288c4550a2245424a1c2c524fd24fe06a807a83c703b431d81e292730e34364451188aa144422c493183823c5203ed1610dbe01f212dc31304b516c68f0840d0a1614022d4c5a90b6219aa497c0dd02ca01e2395c16f1bd10b8e165942c84c3007c1fd400b87121012004c1c900ca0c4c004927f05c63bdc007826080130024005872a925706fc161873892530e4c757491d85ae1034019829a923705c40c54777811e1dda48cc42326551d5614f8754922b17e431f491389fa45b2486c597070e11141ec41f185120ddc0df81f08a8f151c25d48fb8bf2431247bd2f311e34fec97084d10996286a472d3fd067e3a1246ec34117e1235626484cf1a7d2346549833f14fd232e2fd8fee918f215c1a1834715d522fea348c5b069a2f9245ccbdd196e0d34629435186a22e841ab8bf686a30d4c1a88b8a916b51a41a98351171922c64588a6314d60d5c54a48b1a88229a41a68a80915b2e4c5f54891a2422f72442c33f14e121ce9838abc90cb500472a485f829a1a3425a41978a1a065a42bc34506920d045354853a076275c1a289ae909f3b44425c0a51c3d0cde06b8336908f016433786711c61042e0ec810a907f153c274483b80b233d241bd141207a0e02417c47707be281240ec3532841) (ReplayFast.packedGroup 6 0x2eb23f5d2ed21121faa1a6c34d172e0d347428bec869b48241a6881d1779292e52593b2a8bb0d0c55354578a0224229acc33f13b1119e1d08efe849b124c9ac846708ca093411d803492ff031c16d897e86370c6c13b48558a2e215424784670419514e1a089b2841b08340da54438a2e2154247849508ce11941e2944300b20832a25d4190701511e26c9196a88713cc1e253b3a76629b2a0ed41d182551062f48278a673031478f5061a8624182976d2ed182520f69eb8c1283b3076499c400d801a20f2952c00d25494a26006928888df00342374471801a11c25a0c00d16814a76006929c8e8700343a14119801a04628e5c00d239520de0068836a30b00348c249c1801a27023c5c00d0f1534260068d088ac700342b14f1b801a3c6a5a9c00d16a54f6e00693daa43f003490f494d801a2532494c00d1251256e006895a90cb00344324ba9801a2ea271cc00d1c714a36006928c84cb00341325437801a523a92cc00d24b1503e006940ea10f00348435139801a44e29f8c00d27e150260069408a6a300349a851b3801a46caa00c00d28014eb600693ac9ca300347285149801a452275dc00d1d7507e600681f88fb700343ed48ff801a23fa89dc00d2275034e00680d2806b003401a511f801a447aa16d40d1ebd280e1d58a02a85731e41a28b28a84f441c48b5421845a3d7aa0ec33f18f150461419052a81b08b453449338b9a24ca9fec1211d114fee32287aea7c718043f247658756200c32086430eca15b2747d2e71d1d4f769db88f6a7b3409c60953d786822ca227bc0ad1b4a06d41fb84f6a7830d145904a4b8686292a9d9c34915d94ec61a08b26a5db302c2e68c10a437226453251e58c0202b415c5089867e42228bdcbb90b9a2eea844cc770b9a31e272fc5fb0b292a0e1fe8e5e92eb16fc4b5c241061e0a048b2838292770ff430285590bd924ce97391be922f0d04590490f98220d0c552490992120d0c19f8a82921329b41a38bec903f207c60247eb8fd6302a481cc0506862a6240fc33f18d51fae19f8c708fbb0d0458e46d799ba333468046cf875631aa2ddc7dd0c6508360e781b681870ecc844406f801a04aca06406da3c6174c367400d801a3dbc8f2800c80d70e1c1d64027849e17fca084017841a0dfa006c00d002e009c292806f09d1009e00682010706003200bc06b001a009c061852508b216ec0368899002d01ae035800d103e0e0a035c06b00df009c90d8c9d0b7501ae48493b10b7e01ac006806f04ee09243f589751276245c25f8383219a079436b47eba76201ac0378277049224242df800d018611641c185dd03ca240c3f585409207132c26089028fd71eac3f587a90f0645ec348890f12d624cc32192eca76301bc035827ea733146c87b5359a6b20c329cac12f1c4219a4a385383825e3884334848ea6ff010419d53738bf237b29b7c22d1f593bb62e38eeca6c713ac0c753598cd2124a996c5ff18694a4e1208e209ddb19e43028eec94d302b453448e1816201e2457c12f28e219a4185400d91c2003419f88aea20f17ec6f649878aaa17042b6461d840a4f72279c05d26e5082e056851909d6146c27981870c3904a626d8129130e19a424785150e2e082a863c2711345082e1c1820b08a527262fe83b90a2a2722304c6090c65367688491070bd6431a48ac91508a534366868d8b25263672952c095254929c61a08a70a5fb4b3ca034d439afe47cc6a152fb878e0f0c979c5fd25154b561a08c5689f313e4a1352898d1a12dc94486610cd211c243bc50f092911c69bf8876876311dc02483b088df1a94335847108de00d23cec39b0f3911ee3c1847aa4631a4c3f487c51dda0a7c2f74ef18cf23bc28f5c5e905011e3e836878f253d40ae8158fcea00b19948f592a109fd0c4e0aa903284b70724189900504b520f604b883ca453037c03182c5088a48a28fac0c508b1449689091252461375e8fa8dd7268d4b3e26284c115394ae6035804f29113ca61908f28a55711a425a51d7a3ae06ba94fc03b01ba057c03b51d7a3ae39d26cdc08f057e49fa6cbcd971b354a76334846508ce4eb4710524f87564ac43d7524b83b646ac018929ca493197433385b4a48f02b4300932ca47f09144b952398b8a1554a2944cda47213349c18b3ca47326cc4dd84bf136d133626684c31635486620192472529482640e8c14845308a415951e989823cd28eec52f10bd326e63685d11935473e8ae9288a397032ca0091ca8f47017c3d151cd811a13b421f8fe88e8708d4121803485cb0384172874303e5472e346921910c94716065836aa38311844b651b9a5324eca8d3c4c9288d4686659833f189d22e6659834516c90d461a888b8a33b197432a86630cd23eea8c8c4cb15ad2d46333865d0cc619a411492db28ce16d23e7c34116a1049e33887ce823304640938034964b06ec592518581da256a745c1bb1d15395601f8e5484b70b3412d517f837a4bea1e4c671079145d606d9436a2e717dc91c515b89e251728a8c43d249d451630091a68b671a242d9511d82ee1dc2463c29d118d1cae0e8872a844308849f1510b81ae50aa857c4db28f53ec634493b09c4f055c87d45098a12389a750c461247d39d60eb91ce97c717949b74bd38cae197c31185b90d4a45b4a24800496ef01ac5e94b75843a515a3cdc0f10f35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c3f58189140e241c1a1834103d22a6c58e923d0bf63cb46f647eb99a62824670815325751de62748357224e0bc434f81351ace146c8c987f10e661fa42a0874b8cf633cc2ab86130fc233c422d868909691cd61ab8cef03121acc6714723830e15a431a86d70cf61cd41c0834b276e30248c987e7224641d40c487228e6b302460291930fe21ccc0f282011fe22324391c51b0d66301a36bc67b27de33e434a87f10e661de231ac569030e2ef431a834b07020794100942323261fc4399867717662ebc7f888c90a362ec4359c50d08cf251c2348467280518d65de9423176641d428d851f176214344a3846928064edc233461186822caa2b4c525030d12ce1018da712c23a1c02b433589e24a720c3c017066a061a19ec12f09e24a7481a433592124a44a2b86632525061e0c38335067a12cc19f8909252232546378d670a36147c636850d128e11a4a01949708cd12ce00b83670a26242494891070d4a4b64002433d802e0d9c1a68335067a4f6460490750a36147c603850d08d2251ca0184671212525c948446789d250c425c84b307b639ba19ed2910a26242460785fb1bda195c32f86a5000a0f741fb916d0e46303489592db04de0ad219acc15067e31ea147c0ad0a3206ca126c5f92509061e5cb833f1701005e00b818718260d0c1a08aa7165208c60978f70830f1b5c00b81872522292c118834116562c8459383572372093425e9399051e2c7c09193b8849b0d5c2b44231830e292c94886d7002e304460a92ed04620d2c12684bd051e048c4ec84cf25463022147d443015a2152126c34b256e1fc439987ef0da230449518c090a721acc3194231a56e1f9c891867b26b1061e00b85170dae19ec097824d0e960cd41a18187097a4e0c703944310aa08b41d080ad1dfe2a920c3c12f030e3dc4552418786ae0bc4278812f05fe173489491b1032a41443f487e70c22146c3da874f2246119c3f584631f1e1424a388187071e0e8419e85730c6a085c14794090e6a00dc11847eb9ee22a6a233c12f03123be47b88a9c866b005c36b824d0e9604bc33d8c1125da119c25e91290fd61fa460387b508c651c41d0833488cf04bc28b93831c0e08b423347eba2521fc43998ef9235e30223a5c12f0a2e33fc6058357110e12f4893860719f9093600b84f1025e145c36b867b182a340c68a8343155209341d083171dfd1b5e00b8b8106860d0428b8a6515ae04bc9d7889d0a2e04bc12683a1177a2ed48bd91290fd21ed419ac573062f08b41874017802e20f400b9291062e0d045958b21164e2b5c8dc8357066a15a682883ca866b12f49cc8e1a862f005c5259291181630146088b8115da3054976867f05de4adc3f487e7062e301c19a84bd0dae409a19ac7c51d1e208460183a11b4a0fdc607860727890c5e3ca845d0c9646342b483a10756191c19a8c028417181c7f14017802e082c609833f068631e4553874b12ea0c5a3a5c74b292e23da3a5c4bd0daf14b487b431786862a9c68b8bbb06ae19fc6898d0119ba45146668d0f10421ffc490420b841616fc97687eb068625ac9e68a9e8417005c18b833f06861d2c25e88010dae082c1ab939911ee525c97e8a988daf325436b881e900331ec29293ee8e970d0c3a58801103a2ebc66d835720a2336240ec67706861a943398e8f103a24cc5528899199524ce1ab91290fd220841a186a50ce64144664889915452076352921b1039200667f8bb506ae414467e474b9a06345466f8aa91266451466743179816301418b84c9204e276436bc203024235cc50f8da6862f2e0433d8c15182244a474787e918061ed460793a3285a29b200bca1b002e20e49768bed1dba0d5c18b874b19ba344c675845d06862a9c36b8f711f061ffa3a5c35705e20d0c33f85bf0d2a449c3f3860322461d2484483150b9a095c55292491bbd13de5d784c913990c5e29293dc841714945e140179436005c68b8cdd1a02344c5dd8c1319d619fc1ab834305e2117455386d70ffe20043da87830f2a13dc3a58317026a521c1058ccd0ae64dbc23f46d78cfe248468744f799ba117468087830f2a208479a83a10dae0cd608684f6802f286c5d687e90fce448c844946906960cd46768017099250bc66f4017869652041ab9027002e2762676cbaf1786132400b89cc866b1e54904946d06ae0d0c19a8cdf19da2aa46df882125ce0fdc1d08da5199d51b63ca8783180a304460a8c0710424b9c22e8f350742300c08684f714da4e8c6075469975a1f9c3a48a1b28d251b433d947b05e20c5c09a94870a3620a466f84c92901521e25e90f711ee4c344c45481897a284c9f781211d0951ee25e902727323052a36c4bd177a2f0c9ccd399105151a650d8bad0fce448c84487e9241219eca36946889ef146427b546d868651b46688a9b104209045348cc6a8db51b466f81890a4a334aa36c78308ba3cd43f0810d0aae3dc45515469982230549acc921181d48263ca8783175e2e045d8881d10420d0c22e8f350a320e84532810d09ed42266818cff18162ed433b8357124233f250dc7eb14353b768bd8bb497db340c76e8d1494372fb450d4e858a26080c0d88e7502fd2fb64849497103d2eb634992b70cf62ef240fc81f175a1324a0e4bada6b227ba50dc909103e3dc4086941d0d2e1fa43c18f35143520765d78bb91266) (ReplayFast.packedGroup 6 0x296c1a18afc8c930d249f945838cde00842df855b04d64c847d88bd327ee160c12586490c51092e1258239006919269b4832712fd160e135932128924fd208cd11f02310c1634a87e90f061d1c32483048abf00842df858317ca15742af811e8cb3132c6a1411982321c5a2bfc5bf0b5a19bc010857f0cca197c32c893295af118426b91dc95531a3c011808086731a3419c4aa5804216fc2c38581077e38e2551c383004216fc54fcfe1230a0df254ec55d239d2a6e4b085fb0d4a4b649ff4a9796462a361a08c0c95171cd435a4a6d961e0d045fc4a1b951a0d0c5fc4a07889a034a4bad18127ed251e1a08bf6922f0d0c5fb46d7867e314a1b1ca2b09822872040c08106c60d1419f8af715260d1c53b436386c62fdc1a08b0d15261b5a42fc33f068e29e233ac34516e1020604085d10b860d8c3f945078a0e1ac21b1c37d06c60d8433a485588c212ea0cbc469032d19d6010946101a5123e338866b0d52123a231c6710d4a118c3354661810a00d22dbc33f15e114261a38a74823f04c408f43318a2e199441b848e810b462424740818cc216fc1358085010209e44048145945e0e0a040c661028a0204464833f1039051604281448103198404285bf04d63ec404084bd068a217c26784c910aa1424750918f2381020633080850b7e09ac7d8868b068a207c33b885f01020cc492485b7140e2fcc6b98c9b246a25d42844331868a0204330808510be207c8c987e7224619dc2df826b1f621a2c01086030d6e19d41a5851b28520cc464d92350a1219c42308ea109ae4704a008f1b208e12d2284cc6b0ba23232198cbf31ae5020640f8661010a16fc345826b0d1e008442a8081279e49242db8a07122e13a42508331069641d428f8c9b0a124a84211883706b9245e345826b0cc202142df8081249216dc50393cf10aa241c2338c9b200a11349e144678cee119a483c6af0c7d217e4fb85d113dd020642a8661010a464c3f391230cee16fc1358fb10d1e180c35b867528f20d2c28d8c9b08d202042748907122d020623485bf04d63ec4a1486210042217c0698947010250024bac4d712e9282675084d7078a4702503c51b095640c24bac26b0b7e4f3c332868b004212d40a58563064e04b4703494788d24b2469e86ad09fe113420649339682124a48bc4610ce216fc1358fb100421a942848d3d081a445471d8264864f017c9ae40818c4209ac01085bf064e053406980811011241e01094010b7e09ac82182f90cce198c338868b0a124be495083bb257209ea042c26b0d1600842df814927564f6c9fa80852492020c310827d27d2016c0bd48c9a5662c3240ecaed0ba22bda0a2c26b0d1616fc40e40858b7e2024010814524ee02141b080d2903b0bcc40e489d965617445b44855a74a328a411ccdf0ba2353a410ca370ba2284a40fcc7b0ba232da40ec329282e4f0a0a2c26b0d1600842df8329064e49240a2862101a60214404469f83c2034a330c68f10721a3433085d10d1e00842df826b1f621a7c976834123711ffe3ff8801868a0cfc57e47ff97fa0d0458947eb96420d0460547dd8a5a4b2208fc11f00691f6e5b487798682314a3a5d241167d19863a58661189e2a4c1a18ac08cc31d2c3308b648e971d2c2e3802123362a4c56587db0ef22afc1a190388ef316fc3a9c26b1f611d2e2e9868f122e4bb239ac345067e2bda391caf70686295235ac6b517ed1b5e1a18a8a8d7332c44908cb68d6b0d04586469f85e6466c34f80fb06591a7e9d68aca8cc30d046274635972e0d1456b461188d63c6a2b8c0a9078906260a991ee802f005c0338d011776304c68b861119ee4f5c31a8cdd031233ac656945c831318d466e8d0f0aae04bc17883570cfe062428f83430ffe1ae455387b50bf630d42b88663045a388231ac2f106ae18d467586a50a1a441ca2e46358cfe147c22e86b90aae343a308c5250ad3019ca0e445b8c7e17e43bf43178742061e26b91c0826b143c2308f6509ae40ea033c187002e15a40338135097a0c5c267845b0c22048c70e94430cc2049a308c517099e12f4443812f28a5116e8c389d8862f302431a82cf8a2e371a09ac2cf23261f9c8918611062e0d5c09a869f0312116c3ee8cad1495116e1ab91930fce448c0c482f10e9219dc18a82571ace449c28d87e90e8a145c097845b0d4a118c65683430a12049c2498a9707ee0e8420c445b8c061ed433b8ce70aae184c3f0845b19c91a7e17891930fce1d2433b8357062a095c89386030fd21ed467985570c261f84678845b0c6b0d0458f445b88b6145c0978571092608b41d08e21260616fc9244317859e464c3f3912318163024607863502520c5c4ec46358cee4ecc6568c070a3e1d4c35a85dd18190c5e28b8c0f23261fa43da812f1046301c231849307420c5c77a461197021844656834314c918465d986771762119e28f91a2859f30546818bbd1a2219ec2ab86950fd21ed43f08611025e0c5c2b840678ad2061c9ee8017030e15a431a86d70e464edc033413586ae464c3f3912319de062467186a50a1a0d0ca138a9e80cf0d5c89382f10d3e04d46b3851b23261fc439987e722461fa43c184e90e6a019c28685190e9606242a08cd1140e331c0a9848080cf13a46b38357224e111c8c987e70e9219ec1788315059e1a7c0e5851b00ce448c1b8862f0ef2)) (q (ReplayFast.packedGroup 6 0x14be2fd852e95430df41c181d30bba2b0254ac4c509a2289a542c3a9074e305a1dcc3b91509164604585908cb31a3c32c47fb8ff622ba43dc6a510f611a478d4a8d85e61a2c135832d0ce6052c9d493ac950f50847334a718ce601c478d4a65848e01741874a6187b6172a08fc2f5023e0eeca044a578cf629563488a4f8fde1b449b046b986a21ae2523cb43068230b2522ca45149e0d0c5784a45869229c251cc6072249094e04d842083f704bc9ca947104a607ea50dcd891b0636444ecc613224925762968196922f196c3329340921f41540ae8fce920749b458748d596522bda45fc341068a2fe23c7c4ed0f1d22e60548bea916b22d445f485f90be286a42bcd4f099228da40fcd57099228f21b1c8d506c52076140827f12ba0b641be47db86862fd23a4cfbf1cfd17362e6834306822912310d41b152901be0958247046e01ba0cbc19708d236bc98945cb8cd20bdc55b412b86120c3c095940880df01bca04830a8b5b3004a1a8a948b0f29dc3914583818e0314102836f070115fe2bf8347067e29822bfcb7f0686298a2b5c857118e291c524444f950e0d0c5f843b986862fba094c3ab1911009e34785bf02520ee42278839004e04a4227857f0ad6171c487456b95420d0c2b5457f8252113c3478839077216fc013844f0252174c2e58ac706862aa2227c7db077200842df844f0bee0924a078f770cce4de2227c5d10252172c1dc844f157e0d0c625444f810216fc20fc8cb048247e21dcc0810d1e16fc31083b9002e113ca41865f26590ee6094868f0ba2172c1dc8a5700462d821dcc5cb0ba617443108129010216fc2c18d8317c2365433d83b91a621d242bf85ff048a16b42c38aa5074250946b683fd0d2a1fa43a2841f10551d262689187147115fe2e985cb025247621dcc3b90afd1886040868f0b7e113c3a48017048a17fc31047db8d1e008c5d747498252174c2e5874916da0d045544749889e17ec2e585d1025216fc2c18b61048a18865348a8d0575160e34780230b96174409483411895113e2278a4a8ad72aa42e38c0c889f04a42e5823f926625fa094c129063215aa0fdc23f223d04a60fd812901021a3c00b844f0252292a2b5c129175d04d62ad8582825304a418c81348abf09247334135825207ec09a844f8042157c6e791ad076e0bd408f41358ba604d4324431595ca0d045c84129826a174c2e88129234204d42e985d1189e04d42e985d10b7e15aa09ac1fb11720c542fd8081004216fc31f8621089e04d4069452f8e920aea09ac52f02690c5645c831911721f6c18a474984be0a0218ac5d11172240c2fd81fb103e16fc04081fb08c21a241b383510ce227644108f3d122e19ec7dd8695056e1f9c12f874904fe095c9ab831505e220724ecc4db21b9240e55188b98a7a04a60948bb290432e8419f8b8a825307ec52a8129010216fc5dd481f899613442e89187145507ee0fd83191042207c4814821903e242441081fb0492208440f81fb0b7e4da41d085250102399c18792e1021a120439687f111720d0c8908a64917330245c0913713b1207e45c881f0ba62f0e5e1833f068e29f25e1ca9106862ff245cc5251171251e068836e9173208440f81fb049216fc954928a913b0924979489b86a62482410ca4b103e174c324481f8a7a07ea2e6cad3069229822b5c96b06822d92259c673131204847338663096507ee0fd856b103e02043478bb1002e16fc2e984c50b9a352a40fc56b03f616fc410881f04822ec468185d31b2217ec44d481f81021a3c00b8bb10ad607ec04085d3103e2f6c12091210fce1d240408bdb0cee16fc62782f106ae449c18a860304ae4924184489b91960aec12f8823a5b609ea410c1fb292e15aa40fc1fb0ad61f6e2df85cd8ce609044658b51061115ae2e6881f1046227441087db010217445de867b021e132434a83050fd215ac3c19236903f173444d86770b9a07ec040868f1762464c3f48783103e005c2e98a3316ca352c0878305045a29a491b83a51a51207e40f85fb0b7e2a8c45c8bc3161922e61a28946903f020456f8341171517360fd88b9113a173468185d31b222a8c93145cd8b9a174468a8aa3068a207a45cc1fb01021a3c45c8bb117ca005c2e984c51a952f965d88aa311924f042628345167d232664684c518e122e6040868f17624edc46480170ba622e2464cbb103f64edc5f285bf0bf62f0c5d893b7128e23225f2c08116e12f0e98791249137226c5d741fb83f62ec404085bf08b62eee1be838303a62b061b78917818e09a49e1445b922e46620fdc0810d1e019c2e985d10b7e2eec5608367070639e40fd836f0c42116a5ddc37d01021a3c0338bb38ba24664040868f00ce174448bc347122d2b065608343189d2ec6040868f0ba2005a5d7c081175b1a3c0334b9789a2131450e4a558ba229dc52a8343103929de1a0834914ed2dc69d38ba096530cfc5864b2184de0cb258ec3b727e12aa662b85cb18212a3605484fa93930ed4a4c458387725262040c9c91552020492b858314af295c2e393368abf09242af4a5b868227624e4ca5b0ba6171c55480810b062a322bfc5170b7e17f44e49473023a15fa52dca5b0b962aa41a08c1094b72aa496a8aa90b06020252bcb6d0b962c9a3eecd7325421f724bfca5706862be2499c349068229e2324c6490e2f) (q (ReplayFast.packedGroup 6 0x1dd6649948b191d1b5e2b580270cf6182434887ef0e4208c412283190cf61ffc12b8a6c8c1308c42f185f70c1244843f487830dae09248a387750742199c9c6830c8c1308c429788d50dae07ec30448d5846217dc2f186d7049207ec3ba88e915e11b5e118856b0a5f091418c8bb4846308c4297845a85e30bc45754529867e0d1c42f89d915010ee61dc833f068e29ba118c02713e244843f786d10a5e23540338231143628e4a458d868463235412080670a5e27c41188bb90bf60aec12f867322421fc439987e90f6a11cc0138a6907822c141d2852927aa1b5a5dccd0313b233ea582cd2d13b2349a46ac52f13e20d1446a49f18a5e2a2c0338caf004e19ec34887e7224632dc30983511e1927be96f8bac913b3a3c35cd2df18d114be118867b004e1a443f487b5257e2eb2118c231089e14bc1188067004e1ae444e89ef067e30a24f7d1210fd21f1433d930316a20cfc542489d99ae276466f46b9848219ec64685570d221fa43da87c522aa0e8435c42318a5e009c33d82310d221fa43da88af0742455422d4747841e0012297c56b004e14bc44e867b0d221fa43e287b5191a155c8aa8f5f074208b435cc6b90d6b31f48a78c6a8a5f14bc01387350cf61a443f887330fd21f143da915516a20e841a28187175a453c4da8e411661167642c83e31fb514be013867b0d221fa43da859d0a5e27bc4fb914f13e11676013867b0d221fa43da86b514d114be0138747004e167433d86910a5e2eb45dc8b0506822fba5dcc7ef0da21fa43da914f196618cc3038cb68b3b19ec34887e90f6a2ee42ce89ef13ee27c491c89f8977319ec34887e90f6a2f845dc8a9d285a32ba5f0cbb50d6b08b47af86b4977350b4659459d8cf61a443f487b5177216746394bb98cf61a443f787210fd21ed45dc8c811ebe08b412b8bb5190d2ee633d86910fde1c843f487b517721d1e11684610cf61a443f887330fde1c443f48747273e31c45869255021a51c47b283a1194615040af83f49773095c5da8bad247232ca5dac5fb0c3d2ece5db8bb9268e0a0c7f74baf8bc6107a5c0cbb7176a3f943098bbc8da70c3c8f8810d07421b4a578c66715e1227689087e90f8a1ed433d874b8e960d1444e8b1a96c30d149a24b51a73e155c9818b29845a2bee1d086b895e34de4a074ac78bc64d92560c3a1115d2abe3e287b515be3d7c8aa914f045a0e8435c8ad883f709240fd4a9da8223bc230fc2b50576187c557459d995e453c64142578ab23bc430282830b3a0acc12b8aae9257035c495411f8cd2047a2adc55b15391d962608764957719545a84ab381ae2bea00ec02b003929c64e48e5083f72bc427881fa94c700c4a124a578d5248924e4c55d1391257e232895e8d8f0b0436349f381be3612495c0451575149e0e385268f1700fc6c7401d803a1e2a484c1631c610b36070892a80130b3400441f181c207c237fc1630dfd190e321940691df44e4095489d8aae45547af914f25be0e8411686b9165921fe1a48a628d7347949e48da48c87502c96784cb1565019e34780670c8612f4a4b855f109226243348e1d14ae113a321c067004e190c547855f1092399c22d857f045a19ec9cf4643a92e019e34780670d72190c25e82cf10e6113c1a3834309822fd2321c6b900ce009c54788ef089e227492b8acb2336116c116810d1ebe4e7c3dd864310fd2276033857f0cf6019c35c8027151e23bc227890928ea116c124889d26ce1142477d38522b604bc94e857f28e219ec1d0930308b6092457846b980ce1ae477c888491db0d1c19f899c910b26841a386d58daa132426289ee8dab27cc2688c6a8d73019c0138a8f0d7208b4124912f08b51ae60338ef9089e009c565857f0cf61a443f487830d72116c2ec855b270212061d08fad09011ae6565856714e1113e2278609868e2212098c5d926d1019e3478131046223dc0988a9304820c6435c8ac119460c645d089f7226e1fc439987ef0da219ec65888ed11de0a74013868f00ce14bc65986090daa18cc31b85410382479a560c6b904622a4c18c80270d1e019c8df80270f6a4334563914f285a31f235cc1310632009c19f86970fe21ccc35c802715260cfc34b87f10e661fa43da823102622ca4013915506321a3c033942d15091b5e19f8b2922aa1ae661f8e4113c504c6549824106321a3c29781310d721b5c52b833f004e2b1c5608b9b1cda325a36bc68f0dae295e26280668daf1a3c4ee84d100cd1ae609882410a5e2a4c18c86d714ae2e84659867b22421f9c89186b894af009c5498b610632295a5b0c7e90d2244a433d8baa8daf04c4120852f15260c64013833f0d2e1fa43f3912316c231345c58c4f0cf61b5a5b0ca930632009c52bca5714e31a3c5b04a57804e2b1c52b8ac082632a4c12083190d123d9423090710262135c7ff836723820f6c1e294770c0221ac5384b61a19a019a594c33f188639044f34af189e24d42547caf1151e0d0c5fd4af1868e0cfc53d489d8bb22272563cc2b067e3242554caa915823a3c610833f190d2b06616833f19252aa652b8e8f15520cfc5c18a391849295e5608c9714ae2e6a560c33f186228e45c24abf8d221fa43da9303219a453c542833f18f91b5e1a886b912421b5a297c5dd0a5d2aa66448a571731029e30080a705752a9695b820b0fdd2a8e1d483a71429) (ReplayFast.packedGroup 6 0xc3403684df0cf6009c10185130aa2146c17786930fce448c1fc92dc85df1a3c01191870cf64e2c17792c2861b01b418b855f061a0fd433d80270d261f9c89188e526e21ffa1fac53d062f01b4a4b830d004e094c03686d3062d0cee04b8093056d0c5e33d86930fce448c3f487c50f6a137c10185130aa2146c1fc874b062e34b495f8cce862f19ec34987e90f6a374c9cb430d80da525c12986d30cf601b4013868f061a008c34984df004e1fa43c187c5062e0cec5278c89192e32848628c7a8677324c63b8c87218a327a18bcd730a5a11a418b92a123fd0c5e6b987ff20d229b2186c6d30cf60c3464086b918f90c36129806d0da6137c33d802707820bbc64688c918e20e9487142ef9df60e9c367425385de094c036918705e3113c26084f7067e1422177c06d292e094c036918705de1a3c8cf42ef84a601b48c3935284a7094c03682ef0abe0c5a177c56b04a701b4a4b82ef04a60d1433d80270c690bbe177806d230e13ea177c253068a01b48c391210fd21f143da867b004e0bbc178867b1d1e1cd2178c5b716650bbe8c3874a84a701b4305855f0ad6182c33d806d02a2009c8c382ef049e048418686670d2225cc3f487ef0fe20e8438886d10e660fd43c18745053a009c19d86f918fe3264178825316d50fd61278121061a198c2ff866f23ed0cee6458c7d18d614e42a083f50842070401c833a85df19ec01386910fce182c036862105de1da43ba845d0c96156418c8a6c8eeb499458447698bfe1b5633786a085e31b5417846d79c7248fa310d1870c41182e03686d70c160c5a36bc56b0c1701b401386d302a219ec34887f10e661fa43c187450f6a0a74305889d194631c464086d58a8214e41d2842103824dfc88646d3a30e01b235ac20327f90c5e013831708b513ee12285f70bc622e427d4635867e200431a8af48b6f19ec5d692df0b6d18d63b48eea8c3f155c2b6931f0c95182e35a8c8c8a530d5c82844f78fb62a2219ec55f00d90c5e33d86910fd21ed4543411f823e0c2a178c8df11c631dc2a086330a7218dc0e08ab10c16481a036c2f100da2834178833d13f601b425e8316867b0bc403684c9067a134466c433d80da134417884bd059e0f2c1a282f118e90c5e16792d085e30c5c178806d067a273c26289cc867b0c5c178806d139612f416789ac862f01b426882f109ee01b425e82f109a20b3c31a42f185e20c5c442806c862f0c5c178806d067a12f41678347068a266a19ec2f1062e267c03684bd06920b3c4d8431785e201b425e84d1099e187c19f937b068a0cf457642f18cf601b425e80270d1e0c5c16786d30d261f9c89182f10a52008c36b84c5141e226c50945298daa0bc4369867b004e1a4c3f3912300da12f418b82cf0a522eb426286d7944e226c51146d580da12f436a831685e31b4c33d80270d261f9c891868f00da12f418b82cf09a21324178802319b6226c66f46d5859e23c2369c06d097a0c5c16786d4862f01b436986d7062e1dd448089b68eeb0d143694765936e13044dd43178cf6009c34987e722461a3c3b28345062e26f401189c31136271a18bc027062d1d961a2934913751b5e03684d125211b4e30f88528c432374583461f80da1344347867b004e0bc401186930cf61f9c8918c77069a248463d42f180da13445d642ef85de0bc218bc3171df518261b38f3c8b931fec9fc452f87b612062748ab6854304b408e8e38846315643f0406d846201b424080270d2e1f9c89182a100ce2f7c5f38ba517d22c2c5c74481846201b45d284810a5e299a240c23100da2e945ec8a67046201b401382a100ce09042948bdf14d22f4433c8bbf1006247c5608bc6854308c4773806d846215fc2e482a10902019c1188027269a4e4c3f487ef0f8a1b44304861f0bfe2ecc19f8b8d17221814036461f804e4e4c3f786d10c121fa43e2934d1df20cfc5c58b51155118265d393611755172611882a1090215fc294c673048225843528a6906ce5112240c2310afe172424082310542019c013868f04822354294833f17162e145c48b8d17221d9454e8b828a532e9c5d186791bae14a414191e48b9308c42bf848104620a84033802704822ebc2fd8a69269a4e4c3f48821157e2e02294cb9f17362e844018b98890308c41508027115e0e840fd86970fd21fc43da873322aa2e844e88e41179d0a8611882a116c221fc56a42a1854209142ff83190c3d0a86013823105422dc434b87e90aae2eb41a28aae854308c412bcad506822dfa118c4810462095c013867b0d221f9c89182a100ce0cfc6308c5d1fbe3152240c257046232fc1508067197233042e48bfa854308c41e582312595095e1188a8f04ae009c33d82310a5e0a84033824114d20cfc2408c2b189a3a3c60f4481915e0e84626891f18a90a8612b823125a1095e118825700ce4a6a12bc2310a5e32c465c8f07176908c611880270c120a8412b80670902019c29444818cf61a443f786d1049207ec33d848114721b4ca458d56890309240fd867b0da635844ec8d5284af15ac15080270c1208c433d833f0632091434887ef0e420d14400825715f10a86013860904621b5c03384811786217c6eb8eed0c420a849828a6a890307ec124867b0d221fbc36887e90f0617fc3ba84811bb523562ff886b03f609242748ddb11de0c241c6865d0b95)))) (q (q (ReplayFast.packedGroup 6 0x832108c66317a60f7413a830881cb005c0728be30422513c8ca84bd0cba377c184830b045a04340978480866b01bc164c0cb0c590846072920501ca177c31141d1818e18aa072c01701ca0e6c228806d115a0d9c00b89890cce01b4334855f0ad218ec0e881db915e0e7c40f806f0042440a0e8d1870781039600b80e508a218ec16788f700460d341e085090591039600b81d100de039412093f909d107460368f3081cb172c00f8031002e13a409788af0a2e0cd418581d101ca197425d940503b63c7c10881b68b97114430185610b9507460e8814f2672475a2e5c01700da22b42ee836709d21a24011812f27f2145c19a85b920c209bc25d851b11be28fc4d589eb146a290c14386ba87370e6c4c48121292e0264037838f003e385ca1d877f23ae238a240c45b089e2a3c81b83b8873719cc8d2809900de0e6c24086570d12188c207863923ed120600f8033013211bc207439b8cba0e6c2e5434d86ce0d321cdc65d013201bc1c788af073600c424084f7262e188a0ffc1ff120a33a2477cd61215a3572474cd5f0c0e358a2d0c5a10501207e3f0881f1a99229e036870a913b3bd468648318ac245b49a0481f874a0ea469547e1874e0ea468e448b89162ad23d9ca41147651ac51a45c9921e43722c6c5c90b19122e1a18c2e83a3074424545078d4a141a325c8ad1b2e437a2e4c5d30ba228ca29fc9ff067e27aa297c65d14c11426075819084db031c13644f79efe13a21a6c34d21b913c60e5906e889b4a0c40f436f8f9240f425d432d84ca4cfc2d9424f9fb6420c0ac905e843731641a18ac883231f341fd804f061d005e9db801709e20e0a00bc5250c96005c8cd8191043603041c181a926e6114a10dc191002e1a348ca801703220df49c2884909d2093c00b82f31726466c5658673113a08dc13f8f290435093e00b86730322466c93e83828323005c92b8f7b002e2e4c179868d270a19cc453919b02362b2c424806f151a0e5c127920106fa09c41b08383065a08140c8424f8c4623dc274861110720b2428440178a4a192c00b41fb89d2113200bc01706de13dc0fd824f122217fc8f88f952276399c187830902560e3432e84810fca06a41c1436fa20e0e0c1be81ab1ed207dc16a836e89ef3e6400b9497002e01bc1208ddf12d600cc018846b27f219743f041958bc2481200bc01717c620c400b88ef006644ec0fd8383040201c4124865880e300c4344852e802f20c427b837d070608144ad891509ee3dfc2df84f7070608040fb848b06fa0d2c339801711d20c2c334865d00e213a49c4850d0fed01c6185865d0cd208040fb848b03ca20c445782cf00e22a8425e84bb0a3614fc2e481951b263fcc6c34195832a1c2e561834318a117266bc81951af514fe2e487b30f761c2c89187330fde14fc5b993931b0123a61c1867324f9184633985e90c2201ba471c01f0cce1974334945109761b34299850d081203923f0c7e104ee12042d285e891bf40ac82a48dd9a7e0e9469048d5874e0ea468c48c985da151a45ccac30b9e2b3a44ec5dd1011226e22e8f6a910b0a042d282769017365c880460f8c46183a31ac7c30975183e1fa91008b7b1a242b185bc80e32994038421b8d1a0cb410d92891a120e5c2d4915c89170bb4405814e889b0b3c47b860e87ff45b49438ab6821718fc22682dd119a042c06942c985920ffc245863490ff42d43088034904319fc31047db93422ad426389aa89e328bc3ed411f89e204bc08f4803a3ea11440188409143e46a490b48018a2e1cd23fdd1d104ba0b0486b47d3a4420df22d0c5a104ed163e3e983828b1b29042e78a348a13446c1fac50907e90576852815d209d162e2c5858d0b1e43ca2c5d0a10b1642aa3f0d3170cb11f6e8b2830e8fb301741e347d391022a7a3a5c42508a51cd621883c08da7035c06e8ffa8d9f47d43ec84588d730b744a346b5807600e47fb45099a16142232ccf4306f9192e312837c8c6b0ffc4b446218c0e1f4a08fc3b3023d182e10a86c7291916de2198c9c8aff0ea495891568a13341c68a44fb850e2ad227bc19b07050fe6958898687eb402c6884317a3e6196466d42ef9c7250044264257830e24646b9417d86820f2a036c25702fa01b4a4b857e84af05f412b833f068a2b4a0bec17d151e01b4a4b82ef02fa4b42177c17d00da0c5c17786b525350bbe0be8cc105de32fc33d802707ea1a4c3f786d106324c6465c43f582fa01b48c38c91190a32c4a4b83ab02fa19ec01383cb0d261fa43da833da7f6463218bc17d004e0bbc65f806d230e324465384c10cf61a443f786d102a223cc47a87f10e660c3631985410a7218dc55882c50382481a177c17d0cf601b4013868f230e32441778449004632146588c75098a3a3a177c17d00da461c648867b004e1a3c65384c10d221fa43da82ef190a02b40118e3719621914534822d0add0bbe33d817d0d1e009c03691871922329c2608e8f004632c215cc09701260ae20bec2ef067a05f2177c2ef00da05f433d80270d261fa43da8a8708b50bbe036949702fb05f4013867b0d261ffc52788e484a7155c77d8b291ebd05f62b5853d004e05f4534822d0cf61a4c3f487b51ebe2a2a0bec06d04a60c3417784df0406144c0908da7036220940be8e7512ae35ca177c30d05de19ec01392dd2676293c34942ef84a6) (q (ReplayFast.packedGroup 6 0xf761e5948b12fd0f1e0338648873f01b410480270cf61a443f786d10a7a019c324839f06820d241dcc74926c229ea1cfc3cb236a1d22150c51712e60a8423e439b868229ca1a7c34114f508c65a18b4f15fa2db422e8230869b29341a18aee866b2d0c8da8b46865b258c529430f9cba2954574430b95ca2b6457083cb12762b6a184c3190bfe19bc4c085072046188c3a342f7a6c20f2a17ac34f14510b96161837705c90bc610a86c711510bae54a8cdf0992284a14cc4c50df109b6051920e824b0e4c124402b805600b42b24117822e049401a4249a2be34ea0adcb871706056c1248b8e849b349468e84c3143109261fe9044848f1be468f42418b76150211bc519248d01be02c82ba80cf019c037920100ce1a1400b8f6f00de0bcc565919504e20ca4a0b845883f7031c22c41dba1e21674873419784de076c1fd406780de2a4c033407180e2362a04cc7ed07261592033c0170132005c0338a9300d9064601a8d0901f612d2033c06724ae0642033c01700ce06449c2819683b7505c1944197802e065c0ed844905e206440cb81db0bf20204179868f10920c2427b928503f609d47d241db83224e140ed421b92f600120edc19101020bcc00b867303b608b411b884923360434240845b0b5a113c178885f151e0ee4264821b0c260eac4768a8313e9086e5b192af1ae507a601683c70199076e5658190832f06449c2801700ce064400b819703b61a34179867323360c24086822d046e07a4120844d1786086c42f4241972e215c33b8ce314164aec66a421b9fd649ac38241e996c64abc6b982f083b721240c84197802e019c0c882f3061208b40408017237e1ed45e1845b0826217a0c8c01700d9056e6558b88828707a42a041218fe21ccc72040858a1e25b404287b0823f3d941e0409981322342068ca051406282a03ac89d0ae501c66288287158501be03880750892005c0388f6f00de09242b4806d115a3be41b383c1103e4362037c0710a2601d418486631c564fe432e9195002e19cc03688ad1d0e258433483670966050c20788a709160c2433486730cc619748ca82f50cce4fe400b806d078215a4666806f0fee0342037c5dd03b6440c1ed802100dd046e87e908302b6417a03ac0711ede01d4311801700da0d9c32540d1850209e4136819081330d0c1a38bfe80eb01c47b78513002e19cc04c8ddf061226241858237048e046c43d80d1023e01bc9bb8093018206cc09093c3080201d2090c689122e232208fc02d07b60cb2068c0990616046c1848247046e46b46ef868900e23dbc289801704ea034401680930196421c08f859f00eb01b403a411f9ede23243328629218d03461b3861100da22b41ee40998d1201c43348143024201c434486690286034417a8f6f002e065c037811f0182064413f840100da02620cbc0710d1219a40a180d10b6645e47d841438a2612bc6b9852d00de0e548fe819681a301c4090801700e23dbc2ec85690b7e3be428980d100de4ccc086806d131a24f44138977098e15fa068c0d100e23dbc2ec86670cd21a2428983db0a5e431c18788c9043629a40a194310366255c21a945084371514a0a863481a319a434480710b3e03444ae852d23f9034606881218242137c74240d185ee19a43448ab701a2050e2a284ba81a30bdc068814e823f0bd4334851300de006404982eb0a8e421a04cc0210132025c1b3898d115a367203ac09706ce263443188d91332264c4568e9080e301c4037801700ea1464072c0c108a501c608f807101ca377c4658abb083d039600b80710286008c2b480e5023e01b445683670b661c2c1a691090b8a086a0a1d195028619747824143a89e465412684f6823f01c400b83670ce6090428c811f071e0e6a08fc071048214640198143002e039414c806d023e178c2f385690bba0d9c33988af0e160cd41cf83a91eb61fda1cfcd5b1aaa184c6b14335a20a43241d48334848300cc0388143002e039414c811f0bc6179c2b485dd06ce19cc120838f10020e6e00287f6869b217c547861318022b42120c06d06ce22bc38587e1220a430c88b885f0c262a3a0a1c5dd0735047e00b85e700da22b2038c0e508a20904038811f002e0d9c0a190de866b356c27d8c2e855323bc8b58d50823f005c228806d115a2f8c1208071023d09061208a68823f0d4445a88b117860aa4547407181ca16cc1ed80e508a20cd408f83910bbe007c018802d0b7a01c41388e66866b1584a2885191005093632e898882872f0c547860510bd039600b836701ca050c00283350a3201d4037824d06990cd60728143002e0d9c1cf806f0056025c175840100ea1abc286886b00da0cd498b898d12a2249c43188d91e4e229203ac48300e90e7e07283db280a114a1cdc241292e2ed21a6c3db0c4508462cf85e8828702641ca806e81cb005c1b380e502860014126801706ce050c00280e50a324a1431184330422262409086690cce4ccc1cf806e8423005c03a806f0ac251420a1c0e50286084498886572329084604c806f0066519c0728143119610240188519042204844ab820c8423005c072809900de01b41c788af115a050c2fc836709d223dc7b192848287005c04c806f00da102401886290c46050c06882db069a08442ef86831061084600b8367115a0844942434da3521464217889f287a) (ReplayFast.packedGroup 6 0x4c84a24837c8abf14e47308d588abb0e3412543bd876a0ef4a0045478aae181c753452fa16e25bc2f6452d8932216a294c33f06822c520fac2fb03e90cae0a681d506563992279c517025a13cca38450987522cb2281c4c7246d13be30386b70b9e13ba27dc2fb01f61322278c4f114ba0d0c57f44f1869229fa264c26b25a512ce02d8254895f45a41e544138152104a243c6cb25b60ca20a4c26b09be05249fa912d23ba47145a941e9803207a2184c3090569120e9e3914888ff22fc481447d80da0e06033831788fe0c5c24383810402081424185f9024e44d471d847c89070e04104819a87030c5c33884870702120c219843514ae4f52241c317030e0e0223ec3fb01790e0618b848708fa049c312838088fb1b3c1c04335866a13c482443358386071c82e4317890e0c5c19a847d0402180405682bb045a120c25787e889074adc34b86930cf6120a257c7b51ebe0f2c323834121d630aa23ec487066a1196056851903660dec6dd9052866b0e0c18b8201066a12bc25987490c92119423e85290b9912ce18b8201095e121c28c868f0bf213a47a5886e895f1a3c43983490eca13242678b3c8803100452842b985723e1218bc4870a320c5c0568601041239e4a2c82ba862f12bc18b8349068229ec23e8a80862f159c25782091cba0f2c4f78316895f1124243448b8fda4f844a6430d8fe21ccc3f786d10fd21d146fc830c890f14942c1845289072f542658bbc88ff17442b38bac88fb4adc3f786d126c229f2232d2b70fd21ed41a483cb0aae3d7c38b86770c0e48c214cc3a90531118e3f693bc88bb17742c7445b875611fa226c7ef0da24c62210cea7163d0e4648093d0867b285c50e83a51415034655180d0867303ac22a432d9f860cb2061c46501850c7e03387168617071c8e642ef8a9e3d2215cc3e31ee50aa61a08c2683b31ed40ec42a19b76227a14dc51b0d65083691c820c84371834319420d899614e41d3914f0a3e106420383f283b30eac19e415b875615ca0a0c8d511b9032e06583190841032e34780230282188c06585ff265a1da4811874681970764347815b0196050401186230a2e0a8425e8b9d101a0edc185840d0e8d076614d814100ce048c2b585170bfe4cb43b49023000a49c40ec836a82830a6c34780cb0046056c0338027028223dc27486970fd21fbc3c186d10ad617fc3b493350ffe239410d83a10b0a0e44332855d0671050614d868f0196008c0ad8067004e15ac2ff8769041a1a5c3f487ef05721e0c36887ff11ca086c1d085850722199432f8667022a050210dc6330552183430386f91ad505060a08e11034a0aea106c68f1795032e0ad820d230e0a6c346818715ae3d9475084d70fba0edc98a811d04360304065915d06d60feca52800505de21342ba828085df0c7c13b421b876e086c17743918bfe1132106c15b0a260a6c033856b041a25cc32f8e10841b17fc3b490230a264d7c8b8845b198a083405483c307220e345ac821b1c21116e2ff866f0292137c4509143057602a4944444d92e638e405482ba88430a6c22743dd855213141fa430b88c20edc19c83bf076e0bba14dc30b097a0a6c28b83dd0bfe0aec44381a707050f7628b830b097a056c1ee8525101a2e743468887077e0edc08e94011c720bbc23186a7204650fa1eec12304020f744128184853710842ff82b502b60a6c1be44218616056c013868f0842140c47b8643204e08c44758287104a474c7c44421897a4a8c87b8e790696146c41482ea8827145c00d812d04190f7628b92ee866b104c1e54317866a0f2a185c15b06161764a31431590fe00d433483db09750c2e18582a10bfe0ad415d92db04ee461c12f430b82b60a842ff82b505760a6c475825f06134b6c13b429b86c20a6a150c68f0046019c01386970fde1b441ee8648846312f447b82010d39056e03380270d1e08c40ad802305420c24485831506160d045ca830f890e4d82185c30b061d0c2601183088617464456e415b8462019c01383170a7a0a843b4831506320c2c1a0815b17190e7e1418ef0862f19bc289853d062e0a842ff844c862f08c403387690b990a86118824780ce1732118c067004e1a3c33d839f08fa17fc036845b0462008c34987e90e8a0c646cf82bb11fa0a0c04d82a10742091c18b8ef108422cd41a08c1c862f0f2c2108341183d091e33d86930fce448c123831706822dec8b48f60862f315c61c8c4518ca184ca3c424787960d0462e423188b611f42ff839f0cf6019c01383191b3e45cc15d828301361a4c3f487c50462091c4b98553062e3bc479c85f309160ff46b743178796140c1a08e431856117461b42478632009c1d087e90f061d1425782468463009c33d86930fd20c64033831709060d0411883ca85370a6c9af934a895f3bc4210848b8fde1b449b08d32848f140c21082471a35120e6328c3908ce3112240c02308a111f61cf845b0cf6019c01386930fde1b448b9847d0c920d041a48fc3069e29cc53788510e9111f68b98067004e1c5c17b874888b70e7c352850d1c5611421eec3dd06820d24499948b14f5113e033856a873f14f41cf85ff24c2115220fc25116390e7e1cf8067004e12f403692a306964e643a4439f8a7a144c337839f0bfe107c226d0230d62001435c820e883f1da41cf441386920d3a200c34315e5))) (q (ReplayFast.packedGroup 6 0x40a20abc1510316427c050810d1c0e055c28c824d0e96428a126d0a5060e40040a88417234e24d4126415782a2062c08690a502ae413c7038307036a50c48cb88f6860f0c1c21c813720e606ac24bcedf1dc21ac2183c30707af02842294307826e41cc0d3902902a2153c852816304be3f1a0b0c0fb0cc904de0a880a1060e3f1c09b904f02a6125a09bc4a321520f5c04a83071f8e0544050827510b2097c8429029200242640b0808b01b251f414290a5213a1b94250849d119a42848538533215601a40e081368947054405085bf2785125e3b8902887af0c1c7e3815107ae079412f81ae87af0c1c7e3833782a202843b8430783ca01cc0b28f47214a128403981e502ca429440685332142057c8148f4701f603740a880670cca427c7cf803f1b5623e2099c06702650ab68518091059908ae255904e818b49e484b40c1a4463e1a050c0e701d640047e380c514520c1c85580eb1f8e03b483980e72002426406a80c701823b7c77086db12961854156833706f24294115902907ae028424b909f07de42a431d859f0c4d125e2449143071a24e402e85ab0b4e4bec24b85ac81433f1c031803921423e7c29983e9091201742ce90a9212a12b435c857b082a16ec14e80a087af3f1c1bc90a5007215141eb90a11f3e0fa402e90a90c76114420a84030142421414e82a30af616ec84a43d786f2126c852437987da0fc41f3909f215224e48504337838206f425190a7209e42941f38336855b0c1c85580ed20e60ab40e081bf214e2c0c84e433789564282156d09901ce40040758fc7060e42ac06286db0c2a0cdc15690a50dbe1b9c076907328be105431d84510a6a218219bc33708060a741519085111a4252156c0ed20e6128c06a80c50dbe1b9c0f6909901da0de4839422b8db6185415687bc818b03ac7e3806301ce400401c808b01da41cc84c80c501823b7c770815102ca3d1c0af87c3214a40a407d84a1093a428429990a703820f5c49f86d91296482c166859d11f20f4484e9095213e0e14296822b00ba00d21ebc0eb1f8e03b48398165214a3d1c0a8815f2052128407d8f9f0912019c662430781d63f1c0739001007203b406a8307094e42941eb90a710063e7c3f08079101b12747a347e19006428422283d7214e426416280eb1f8e018c0739001011603b483980d50db21f8439c81bb20c9200e25390a507ae200624d90a687af129c852830721320b1430180eb1f8e018c07390010072022c076907301aa111c0e0888b24f2252c1eb8f9f261603ac07684a11e8d0f5e7e3910b1e8e12841eb90a0894f035407580e7200203b48398307213e3f1c01c83ed125e129c36d86152132031c559809d212a0a7470047e18db6185436c8307213e426416280eb1f8e018c07390010072022c076907301aa1f8439c81bd209e027c20b90a30feb13f473a47e1888a11048508913214516b607f8b40894f1b6c30a84ad21310c1e84c82c501d63f1c03180e7200200e404580ed20e6035476f8ee10fc242842228307214a0f9c49786d90db6482c16687390c2a42740e081bb037a429c832904f094e12b61429084894f040c07580ed0182129c492868d063a16b449444a78206030425684a707a20e145a0430781da41cc18384a3838206f48538499893a413a183c7e12142111484c82c501d63f1c03180e7200200e404580ed20e6035406280c11dbe3b8444592e312961854985929f02a23d1c3e1828520521264251814b210a12248af8929060e33123f0d099058a03ac7e380e7200200e404580ed20e603543f0849b0942429c7a3844703824c2a3f0d099058a03ac7e380e7200200e404580ed20e642940b287e10956413c3fa84411232428a3fac1bd01aa4c2a3f0c0eb1f8e03b483990a502ca4264162806301ce400404580d5214e14dc22381c10fc51f0e8398fc71e8e057c3e190288fbb38fc71e86b08a5f155c2974765a62e18441be8623041d1d4e0338b3e8e8f0914065424b9392092c538415582aa0bd2385c0ad10551c166f991aa8d9f19fc28f93d28d8f31641a0806716dd0d46456847d06a11aee101825e8d7315ec1e046b78dd60d243de46b38712105c6f3869da742027a334c45312c25052332c489198919764de89c72116270a325cb5b0b822d5231cc08f13a918d630b840487af23e41eb90e90b2e427a314c0f309da149a1b4c02706d1170e60880672761139612284e48437170c10d4625a89e179c1c18179103918462f3858e8c0b009c74b45f3804e4c722f6cb2b068230522e5c6b500ed0e762fb840d12320e72198c069012210f493f4327836e06cc07e86f2854b159c5d882a480df017c03742a588fa177419882a5064e1184a38812d0ea617743388ba90d4e172a193c5ed0bba11f4135833128ca159c19387b0854b11f4033856705490cc6033847d0ace0cc4152c2a500fd0cc63328517106e124c1d08331097a154c92945ed8bf217742e5cf53186916f615688888b77087403382548b67009c34945ad894e12b48af459d81b6366a212c4251c311616223844521dd160ea1982788a67428422190a688d711ac29984ba8aff18040568519259915ce28f918b1e6914a6352850b27c507460e8845883eb1a340fa44e594d2032a1dbc529221e2bfa08cc50f09ca046488f83b7091915a62fb85e326021fd44e480348ac3) (q (ReplayFast.packedGroup 6 0xab438c400b807e24ba000c045213e000480081a720e6068483281bb00d6144c29a80bf01423b7c770800b1f8e00fc06e81ef0e3a252c173807921520fb43fb90a508aa10e46b4400b800240040d0906500aa01ac0508edf1dc20fec0b4904f01ea002c05740f581ea14d476f8ee1085210e4851914b214e13b421f8526808b0004800806b01423b7c77084350f4a002e4b0845480030454832804520e600047e3800b213e0174035851301423b7c7708123214a12246b484330201048e06b8535017e0284091813321420f9c88586db0dbe185437381ef037e42744e0909502732acc84c41339ede1ec40118454824700e406b8edf1dc21054219809f22961bac85386e720b50456022809b00d6144c291404580023f1c005909f00d606748328e830406035c0318535017e152489e90a721460c2c27682bd102207e2000c00b213e057482780bf00d614d4022916520e63b5438d86150e3a49140de818b024602842898ee10272000404f841502030f04715845481f342ac1629098808b036483982030315002e00580d701b23f1c8b29072801701ac00590a501f2413c0228535017e153c83981bd12aa129c84c40f980164294022806b0a2614d405f80a11dbe3b8424e90a7223a3f1c2a79073038207bc38e871b12961854173809f2152105471a400b874201ac07c904f0016040408a8fc68203419425e804500d614d405f83ed01ee24ac885841521461b7c3738b2520e61524176868d28fe3a0c8b784b0801703e482783a100d60674839800b21420f7c1c38101082a105c85181151f8e3954853811789fa103a08ac187009d040602280bf01ee1bbc7e38473009d002e0ce907301f2413c022806b0a6a02fc0058415013e1bac37381ef038212ac853400b833a41cc04a804500d614d405f80a1022a027c37286eb0e6e1b9c0f780bb038206fc853909d237a270447f90a31f3a002a07cc06b008a04043b186eb01f2027c8508415022b105c95090a2820301ac29a80bf22c21b9c3e08ed520ca067483940f9870e0f7c0228535017e43d41e89097214e02ec22290a30a9242ac8398ed512aa1c6c30a809f21321054151891d212903de88580d7157102de15e80d28023482c91683d1002204e2027c0fb009e05a4099406b80d603dc05b907302ea028427b8458816f079407c80f701423b8461e8fc701ba040405b81ad08b223ec3f240b7820202dc84f80f7187a3f1c01f80f9017e0284800889f01fa027c374894b05ce442c8548f9f0946176c2298e6f0a3210ea080c0b7213e03dc61e8fc7007e02fc76f8ee10346068480080fd013e1ba44a582e721521fdc25140fd8142105420b943b28aa487c85140f981ee02dc84f806b017e13a48a9817702d641cc7e3904f01ba00fc07c80790db248b43e090650342400484c84a70eb103e625180f700d613a40bb8fc7016e427c0508edf1dc20fbc90690a881ef24d403590a511ee019c76c40b78142040407b80b708a503de0bb8958816f040407e8115214201ac770843303da493482780b722a641ca05bcfc7017e10d48008423214602dc1f4843d0716035c10c8415022e0f6451481bd0db20f3c91687370eb604f420280f701f21a042ac86170f7d07b627092851989045e7e380d7007202fc5884101822a428485281011f8e0f5c05f84350846400409b90a28203017405083fb00d6019c85280a108b2513c76c40fd822a428403580bf005e00a4018810101f603f48b8904f20ca070c3e0924522c21c7411990a5096e1a1447b81171c3609f47e3916520e610d480080d9068a07b213ec6df017e0f9c8858336846703ec82780fd20ca02fc3e087070c2a01ac8b8841505a608cc274915302ee41cc7e380dd086a3594800423381423b7c77084e10d0a1dc407f85750aee09f208ac06b00ba0e343d0811500423dec8ae85d521510456035805d0f420e3476f8ee1046604542bb916701fd045605081150ee201ac02e87a107ba15d413e43dd80ba1e841c683c30bfa3b7c77080ff0b02168c49c90ab093e1a14852802307ba365a119c06b00ba1e841c683c3006a15741098567210a105484c8233066f10d4800406b80d60f5a183d085017e3f1c84c816385560bd20aec169031501ae0358ee10b6e3ee209bc3e7016f02dc885406b8a2a10542398ee10912102c84f8c3d1f8e028476f8ee120e601ac1f787fd215101ae06e803f017e01e436c86db245a1b7403583ad21420044250875b209d02fe7708151026e41cc05f8fc7066e42940ae816320520bb4183919711ee1dfc205c12703350c1e0338ee1026e41cc19b80bf1f8e0574852816320520bb4346815101f63b7c8a68085033a3a0c2a490a720ca0c1c800803901ae49ec662909f0d66428c212840a810b15342a4818708c210cc2588d991c560212253c29d05460aac84a943321090cde09b90730a9e02fc76f8ee1066e06a492f84a38142116219bc13720e6153c76f8ee1066e1dfc0cd843112f90cde09b907302a202840ab40bf826e41cc0a880a1031602fc61e81578a9e055c126c96509d1055e2a7845909ee465432d9470817f054405093c3026e05440c5909f20e6055c19b902910ee028403387cd210a42941fd8f6f049a007c23b830720023b7c7708841017e426444c82ab0fb62a62126d0a508ee42841ef83031635055e0a8815710b2) (ReplayFast.packedGroup 6 0x12400980bf0a9e02c47cf80fd01ed02c60009029002a427c0248013209a126c20a90a705ce027a00ac2330027000400a90010222013408b8013213e10ac1854013822e0e5405a90650162429c0e38001205203cc00a9001214a02fc3e886fd0026063c2758578822f02c485390a52142000481480b520ca03cc00a9001017e048c13e909e82230fdc7e38111022b037c84c40b1816200548008109885e10b424b40b1a656427c27c8001205202d483280f3002a400485280bf1dbe3b843e886fd0026042483981ab081e298c28284eb031e02c40e181c50dfe413c84e8fc710b60a32084c0012052429405a906501e602fc3e887010212077c0b440b5802a400408a90a7085242940cf9073081a14dc0009029017e0e141c78395213e428423b83df016904562148116802b429400090290082005483980d90232429c08a906509fa44f484f84770fea413c0c485350d99045600a90730232429c0009029214a03cc0dd816903be04243808eaf0346427c38d913d24264d8a084c71d03d900561fb8221214a000481480bf002a045484f847703e204c4827810920ca05744074109839e0e548b38109122612d208ac001034d005600081f92142429405d904f000240a407880bf07be07fc08a90a7002a475435e90a9088a18ec85540bba14a000481480bf014205b41fd8053213e381c4174015a1420e1c000902908ee01a4020808b017e028407881ff214e075408a91d507aa02ec2c58813002a0034383870f212a1b7437b821707624a0c26a41ff9c4e458c87a413182da42940009029017e028476f8ee11cde0fec3e684a900a604c43628491213e23dc23b8a05143a2a8c213914c82330fdc11080012052010485280bf01423b7c06c81c10a6e22ec0f78415034e1c7484f927921ea046485041f1800240a48528ee11dbe028408c8423213e11dc2138415072a459c73780bf08d207c485392ab03fe116429a914d28de41ca110cfc701ae04420ffd0a7000240a4852909f08ee49cc224869b25fe23dc0ff92c108fa33746a283ed0a6e3f1c0b6907283e313ac0009029017e12ac27e904f20ca070c5a64119872a45bc08c8454823f45bc1ca8a1f0233114c92185068223428c050811108a63b7c7708424822314d4852800120523f1c01d80bf00ee1b7c37889191d6e427a085cfc70216421405f80a10c5e112431d90992156037c16283550dc248ec94a82e920020a7478f410b8af6000408f8415086a400406b8001205200ec05f8eca820f42141559098813b000481480412132027485582c50c6216f204ed09901b600048148041020e1b9404e829d054650cc84a4107866e3f1c84c80db031600842df808b0002028476f8ee1022204642be857703e21164229856908460ed40818109020e428c827866b021601948b3909d21420b0c0e4943883e3426405081f101a64a940eb821920e507c629a82d705ba425484e82a303e2080c83941198142046411083c10866125a110c0a10232062c0008982823310c4229850f0781044600983371f8e426406d818b000240a40208119053a08d404e86ed022248ec31782e9057e4254a2d80068233482c19b8fc71dbe3b8408c818d886224b2088c0012052010483280f3017e1ba438081110dd61b9c05084590a6a2c9483986bd02da0d0419a818c8233019c110818b00be00842df80a10672118c22985f7047204641e18365071a428c84b90a0866f16fc039827e86170e3c771916e85cf1ba492280f5800240a405f84a101e90b967e39085017e4f2c84c427d85ca000413e42e58856385424584d90046287a119c23308460094156d04d20e509f67f68e148467108c9504219a09e06c6000902901e2010405f8f870e0e45848f686b7022102be0009029014210a40f990010dd21bac30a808b01b21c0492286e7046611640d89065015e128409941b181b200048148233017e203c23987c1209e05c427b40af800240a4057849d02673e1c82740afa14201a40009029017e0284853853303824b8c40982bd209e075c90f4025a142028476f8ee1036208647e3802508aa114c8538133200201344b080ae8433037410c86df0dce02842298233817e14d42a281ef0382429a10cc001253e40a20d8c1e500020284229854b0361068e000902901e602fc85281a30fa23f1c0fcc1a7213d07ce0009029082a10a4295900083db4264000902901e606ec38a818f09d6028490f81ed215607cc8b690a083e706ec0468069088a250a0f6c0bf05ba426409e909c834f0e3c0298ee883470004814816901ba416c48490a7213e12ac89e90a109d60f9c74541698376000481480f3209e05a47e380dd0f36242438a909f031e13ac89e416983ca000425e817f209e40a407980bf0316427c3e8815d8ff21bf209ec0e10e2504ce29a800120520284020813320e6153c95282bd027a02c40e6909d05aa425484c82a3013a4294374927921ea057209ed0a5011604f406d909882bb246484f413d888601a493f8fe924f213ac87a913d213d04ce045844300d2000481480bf0142070406c87e303de0af438e921f248a075c409904e824743d408ad37d0fa10406050809711fe429c0009029017e461483989c101c2070483284ed03de4f9c83640f5a1f6413a035d06501e613b40c74045817e0284a3e837705ca40040f9829d1292))))) (q (q (q (ReplayFast.packedGroup 6 0x193c76784b8803b004c85180bf003a04dc852401d801e0ab200ad04f082a004c85190a1087a003c8398001205202fc76f8ee1033e06ac83281c3213200547e3803b01be0074852854f24be114200ec3e700f2004436c40158356193c52c86bb08a21fdc13c400f804a005484f800f0026428c0009029003a400420b852b0dd21854922809701ea428200ec02500c2005400781c10026428c0009029003a42840588331015e49140358f9e803b0094030801321460004814800f087e024405f84a1209e03c400e40af80c2003c0e08013214602c40628330813b02749ea8452813b10e43eb8e16812f018400990a3001e10fc0e0809100d202c4971406b9f5204ca012c0610026428c00a909f001e10fc0e081e50122000481480a11dbe3b848528477004a3f1c0359065012a03040eb8e07012e0fac85480d3013a51543608259100902768528015213e004c8518001205211dc0078091087e07040308e07012e0fac8548537017e028476f8ee10a2614943fb84552132369407087e3126e239c1708842812f003c85285370a3607946f18cd280d703cc2768eaf1f9241b2030c061209e426405082c3057e0b1484e90952156025c46640618362400484c82bf00c242540228279055e50ca030c0132146028416182bf058a427484a90ab020214d422c40458c7603e200ac015209e00048148f87248a1c7405f804501663b5429a80a10362400421a8452808b003c00a904f000240a40788013214610fc04880bf003b018484c4015802a3f1c00e906503ae025406e8001205200ec00990a3001e10fc0e08091017e028405b930a803b3f1c00090290026428c3c7800e802b004c851800f087e0004814818b02e2429429b80150c52419200ac18b00a63b7c770809502060054850838d2286459c01a918709522ddc4c2801c802b003c0c58171214a14dc00a8013214610fc0e08091017e028403483e5215209d4842909901c201143f1909d058a23348554015802a42940359065012a02740eb80af12363f1a057c0132146003c0009029017e0284031803b01ba01e436c80b7126102760009029017e413c04e8fc70076037403c86d9245a3e1a04ec015214a0284029818b0432400421a84db0326138424083c080d70054852800f0026428c000902909da3a2c8368fc70e2a062c92281710265005600781c1017e14dc00a80b103dd005600781c10026428c00090290e36484c0358ee10e36185404e8edf086a0004814800f038214dc00a8fc7097a29640d282790fee0ce204ec0012052003c0e08537002a3f1c80080af04ea027485440af800203648144015807624bc6f88860801f079400990a3000240a48538015214a003c21e8441214242ac07b80af1f8e00ec49786d9245a12ac09940af83ca429c00a80132146003c21e90a1000202bc84f84ab0183000481490a508ee079400990a3017e413c0bf80f104be030480040f7a14a000405083791f8e02bc84f83eb21521b24255801f02fe0fea057c7310315003e007909d016203dc05782c3213103de85380692142019411540af801e42740df80132146024439c8719017e02ba06cc1070f79030620b88328163038484c40af827a4262012c06307da03748e1800a801f005485290a70026428c00090290142078475d9095001e427c0248477071200947e3806307da037400586d90db6252c39b86dd075a105c800809311fe42ac31c875d037606f427590651cea413a012c00120520054852800f213e11dc8538013214602fc050802521560d7c47f9001012a105c41980f320c9009600790a703c2028475d80150026428c84a85eb213e000481480a11dbe3b8484c802504ea421410b8ea50f3e1cec8008087129e1054229811108a9009684c90950026428c2f58603000240a4852909f08ee42a41f586310b86241c24a8cd8801f429c0f080a11d76425400a90a503ca004c8518001001e3f1c0c5817f095642841c58025215200841f288ff21563e7484d858b21320f4c318861a804b07840508ebb212a09d48429099004a4974855402581c2085c00990a3000240a405085eb0f721e7c31782df2001003e85381e101423aec84a8015214a004c8518091000240a405f80dd001e0f9c1bc90a1215612ac165941f209d003e00090290076429c0f080a11d76425400a90a5125e1b6c30a800f02724002007c6db23da1b646fe8001205200ec0f080a11d76425400990a3017e024c3d288ff0d3e0a748558f9d057a0b8c148800f065d005600a90a70026428c24d90a1087a01a404880012052028476f8ee10a8a114c22c8415015e427c1f08025215218ec84c90ab01c20b1497186150a56096480040afa14e1514050845308b2005424d90a1086210d480080af12b205c410c40af9dbe3b847e383e90fee42a200ac015214d00960de8498802b126c850801321460004814849d212e045c8274013802600540608800802b03f480080b120e600048148015213e012400980bf004a10540578fc71f3e03da060c0b120e6070407e9001000240a406c8013017e028425080f5209e1c1c06086150a6a07cc22940fd821203f208bd1631f0d04464b0882481fb02c4839801301423b7c08f80248163004c058900108524132058c0150026000405881790a9e066c82680b59d3613da058cfc701ae00048148015213e) (q (ReplayFast.packedGroup 6 0x26d41d580211386422c05d40b5813a02ce2f29204813b27144d98021016a270a012c09d136e00944de89b3017e00844e189c72722181c1e540258e16009204ec9c5016e26f401080b31385008604e80d9004206544de4021816e2714062802081b3271401180b71379027607a89bd004602c440b4021936e0f2c4dd866d138e00844d9809d136a036423c85f70d4226e2010c02101e626f2010c3cb01ee26e40108769133503de4dd84cd0a3e03dc4de92ff137e1e9c975409d936e271c07c89bb074202744dc851f26e9027607b809d137903de05b89c501e6179c40b40f3816e03dc4e240d9937a26d407980f501b226fa07cc9b3097a03e4a2789c481f302dc26589bd015e26ea07bc567136e26cc1d49317137e3dfc32e40f5816e089c4e240f3937a02dc4e28683016e46544e240d9937a26cc4db83ab24721eec396873301b226ec26688750a721be41fb851b280626e206cc9bd018b02dc6d089c481771b144df40b78d1e11f405d89bf0796155c05b89c3138e1814116807e81870f2c060c027061d02fe7b789ba8177271c4e292a70fde1b443f487c50796155c0138679226208b401286130bde0a0c555821b138502de4d980b5816a174c95b89c6816726cc0599327016b1fbc36880b50796181c4e340b58ba618ca059c4bd13220e42058c5e1004502be2f18ae3004502862f18ac703160a0204ec50b0d4a38aa04bc16b02c101f624e8d7680f3030c330406b9d020a52030c6070a5d011e12f8326808b011402380cb048a1c5a023cb6500c2170c0238b43098a1a5c3f487b5257e0f2a030d29916c9011e0238b6509ca1922023c061062e02040238b5b008a2cdc8c389c3099e1a5c3f487ef0fe21ed43a287110e662c9c1068b7a80c3011c5ad8b13230e270c267929902421a5a026c3cb004e3bea023c5250ffd01165bd8027256e1fa43e287b50cee0f2c0228b6504a60c7a022c70b0c9100ce3039322804b266c010c343135d00761008464802b00cc00f825480273f9c7ee401180ce0aa459e400f82a212f449a88f6801b22b483b400180223f1c006800f20e6004c8518091000240a405f80a1002a427c00e90a7087e00841f783ed21524294250854f209e116407881cb008a0132010c01d214e000481480111f8e00ec00680bf004201f407a4021802a427c0079073000240a405f80a1214a381c23b8a05004210541018452804302fc00080152052427c85284770022004c851801d214e0e247e3803b001e41cc1d687570dea1cdc3718de7221641940cf9000803b005484f80111f8e00340009029017e12ac24d84a503024294248847707da281200ac01d0022028400a84530216115200acee11dbe0284006802120020074007907300021054012904f094200543d18011060d00967708edf01420084800801d008e0094853404780223f1c06b8001205200ec05f81cb1026400c3834021886a016404e401d84fe00460079073000200442a781790c9e413405a86c080230034007907300023b7c77080112286014c0c5838d0d1205b400a83c30f4210cc2ad85d9215216d4980802110fe4c340ea94370d7900569398f650efd00460009029214a427c23b801321460e24024800f20e602fc0508edf1dc200440b68203209e114c36080f1082a14642fc811308761c0c14986f521520fac1d640118002381c81490a5213e11dc0068013214602fc05083fb2952097c3e68a05003e4004095915d082e26dc3628a151b4a0d243ed400d801e41cc00080a12142003400880bb02da062c0ab40119dbe3b847e380111f3e06347708edf001e41cc7e380111f3e42841f390a507d242a42a780152002114431e8c350d720b9200ac54f035610d43fb845080230004814803b0026428c85080bf1449003600880012052004c85190a1001e41cc00e87071d5218548a8800d214e13b40309064801b428400990a3209e004400e87071d524544275861524260054007907303aa02840069095000240a4078806b20ca254c023909d041240f2035c00f20e600048148061833e400484c804101b6027a023c00f20e60754050800d212a000481480f112a6427416e836a802b428400990a3071610f4827801100c20f6400e870723da0054000902901e202fc2c590a904ea42140238acc803b004c85190a1209e0044030838b087a0f6400a8001205203c40348091017e02843be8ff50f82494418890a720ca427404a88ff0b1642a413a9085008e007420287730d86085c6dd9094803b028404a88ff00260072030c001205203c400990a3071610f405f80a10ebe1d8c7549161080a1df47fa87c124a20c448539065213a025447f801d9b763e7200ad04f2142004c8518001205202fc7e3803b002a007484b4015802a00048148fc70022413c0788013214642841c5843d001e41cc04880bf07ce0fa485290a903c642ac01290a703963fd4383870f1d521d9c20283d90c2e013608a8eb4804b003c83980a11dbe3b8476792690d79005600090291f8e413c00990a3214210f405f8025213d00460009029209e004c85190a1087a02fc00a909f082e40040088fc7004b3e7c02488f9003b1d8c3b391610dc623844094011800240a40788013214610f40079073017e01340cf915920ca42940e183df0fa2004437e4015882a4284007907301420054800801d1f8e) (ReplayFast.packedGroup 6 0x1e628b8e110bfe01e426d80bd048a060203cc6a90cbe094438586a508c2123498a8319000a1aa442e80bd236e0fea02cc66700b248fca239187010a01e409680a3018e099c1fd827e814701640c3919d20a603340518e6b056d036641c81da819b01640c3919d0157414c229408580b2259203cc05908c251c48c3812d05e60be417d805900f202ac1e685bf030e0214333866308c219c48e3878d097a128424d81150bd217ec1c180d88157145430080cd015600d41ca8da481b30edc34b87e90fde1fc43da87450e421ccc54588e5252219dc06c88bf2596184c2cd40d98e2203e41e5820d1fc6184c59a407980f2016404282fb05f2199c23085150c020334055803528a20a3c204818880f342bc02c818705f6199c331868d08c219c403c85fb01b2097c18488810e865144a2a810881b317ec06c82b680f30164037c18708a1016617d806f012601e402c82f9006a0ecc8a040b7a43a02da03cc05905f20bec0378093006a0ecc331867112c2028c22a406f810a118403784d723ba095c6b8406f80de0be417d818d00f211420c6c2f916d617ec17d806f00f22dd415b40d9a8aa3eea03cc4610a2a180419d807880df02142448485036d0166042805d00b201bc35781b68157118430080ab21760eea03ac18d0a821ea43d587ad0f6a1d143a886d11e2e318c03a883d0b9e0fcc8aa86370c66101c3c480d8831b35f46c08d251afe33dc2a38d78810b198c3468671031a135c28780850d61063e41c85e90c1d06360c685fb0cc644cc22b418d8cc630d20c4c2fb132e4fb48d4418184be0aea0b6cb2f068230620b4c58d0049058633783bd0aee11c20aece2d1c5e1ac20abc1ab070504f61d2850282731ebc322845a816f00841a080b6826f0aec15082b2826717042e285c28263208c159412b954e17145614123868a03e2060c3cb004e3d7a05dccb516cd02de05b89e5026227b433e8123097a02ec05980c113be147c99240c18256276c4f280c113d217e4998809c826304ac4ed860313ca027406089e90bf21652095c9e513da04ac30989e6825702ec05989ed13ca19f409184bd0256146c992412b813a009420a89e5018227a409583f710ea278c2f0839c8257048c04e84d913ba02ec05989ed004a4f7ca0189de8183048c25e80bb016627b4060860d0482432c0f2837506960dfc4eb4123813a460c342809c8177149405d40c1813a1a14060936d13c5030605b89e50b8a009205bd317013b27ac01389ed016e1fbc368809d13d24d844f3409d813a008c4f140bb80ce214a05bc9ed256e27aa04ec06713d602dc4f68021256e1fa43da87e70cee03044ed81d913ba145c4f380bb013a0c0405984d70c3d03064f580b713da00841a4899d256e1fa43e287b50cee094c4f340b78ba20092058c0810d25027605a89eb004202c44f4936110a21f544ef87b5013a1da44f185570ada07641d0933d13b902c605a89eb004202dc4f180b10bee3c0c40b89dd27be4cc44ef40b7816a27ac1a4899d0bf64cc44ef851f07fa1e4c97889dd258e279205ac0c102621ed4013812308fa4adc7af87ef045a02dc2fd8acb1fc6008403f8613016902de09887b5004e048c7af822d08fa02dc4ce834115960082091c0c1016e009c09989a90cde17dc3508123025504ce099874700ce00841a089e28267019c01083410e16278a060c067004203041a089e8826319dc0138e488257267429a92f5260e12f41a082cf0041048e28f89a50686277a012ca5b004904863528704823f074c195400b87da002a08cc0ed1d9d045e0228b78822b1a2418a405180a2065a03ac56700e9044e10a87fa82232e7447b410b81024ada084c0e70cd2487a083c10718e2005c3f5410780ce4f0207ec341016503e60808b5d217203e45ad832d09ca2d5422e80fc820342e407c8b5b0c220cb207cc3cb16be181c0808b550aae03e42108b3081f30cb407c8b5d16be04045aa810700c103e60808b55065a1a3c01380f90c022a945af4101865a0c645ab8101065a367c7c682831de22d72080c32d02022d540848b5d0632367c1cf8b5682130cb40808b551b3e091490141078ace18bc325931716ad040685c838116ba2b743178451163e173c791832d0a522d24080851526362d7c05983a106ae19fc2774101963e0044266889a81fb2d5c941822d0d1e03e4534832c81f32cc45ae8b5f0cee4e7402640f78d2e292c8898a4481eb153c0cd40b38166311c07a806709ca0cb2059c0b301eb019c61f8af501fa03dc6238c090ba203e44f08101021a03d41008e891cf5040662492b706921fa453a940d0c8d03e60338af501ea04040338c3f01ee311c07c80fd11820e0c1be81d306c2281a080c0f7188e30242688067187e174407e8af5188a1a5c1a487ef14ea1804624820b188503de07e806715ea30fc60480f7188a3f0c2e78c4300c2312207bcc3f257a03da07ec06715ea30fc6048c1b01fa311c1d393171882089c91c80110f761cb42818f2313c103f661f8c090ba2306c1d38c490cee3bec62140f995ea0e0407a40f79efe11f462340f5868a2fd2079cf8b07c63de206cc41d1a6d03161a28020817f0d0401240bb9ebe0d044f340b78692009205ac34113c902760108349133900960338021813a089c012802108a202d44de80b7138a137405a89bd016e27144e389b7004a))) (q (ReplayFast.packedGroup 6 0x43c725402f805e01660338059112501be033889280b30d0446b402f8cda019c2f886a0805b019c859401f80ce007c1a483431601007e016801f07020a749c2832d005e042c3f887330fde1c443f487450f6a0d24040829d06860d341068aec805f007c1c0810b0fce448c1a4802d053a4e14196802f06862bcca3c83cb2746184c57e82a5047d00be00f8381069200b49c286a3008a4e8c1e5402d80ce00b414e8081065a291426080f6805b1a3c1c0829d068e325403392dd256a4b1433b85d122261a4200fc067118d00661b8862f02a23dfc00c85e30bba007c1c1802f005a0c44292837d00b208c427483af21a63f5c18e8321064a000413b8411217e0874243405986fa02f428b8501024e206c231831b013100b60a88f7f0032007c1c1802f017a17742f18525006200b41d784e9049a049c28087ed08c61962016c37d0a4a178c01688990efd00be29281a9005e00c633884e911ee3d22017c0bd0fed00b60ee814f005e006c2908f80803f0e0c00c82730002054412f82751efe03a48b2895907f6007c420802d0a321124088863b06ba405c84890ed21a60bc487f402d8a4a1dfa00cc151003200b4018814500fd00c600c8151177500b600c827f101209a43e940198b1e00b4140881d04fe098c0188019059239cc12a4031805a09fc40e949106fa0c84191815104c60a042c78f7f006239cc00a84b3070603b434f915d075e215441f4031805a2074a48862c805b163c0168f7f06e2054412f8059028a054412f858f005a3dfc1b880a10062009c0958f8900e2171460982871a1d00c686a901b218245d439f861500610166363802721aa406c8608f91057e45d453c8ac50e821cfc1458ef70c2a0974000826f00630a14849402d8446160a006c0fd01f1001628b800508c200b40da80ad230e4eec279947100f23d9405e807c800b01bc02c8517230e00b423084f30062089c015800500da0d9c4568fcf21ba00340128a3f1482290c4e983f1104100361b388ad21ba3f3c2e4816505da0032002c06f0a2e00b400286710c3a1442037c0050a010166002802b0ce201648dd85010a21016602c84d7000a140428b802d0c3a116202cc48909ae145c8c3802d08c213cc0188005025e089c015867100da22b486c8fcf28560f8c86d826d08a6127c24d900d0b623692018d16507f6038c0d94005844e00b48c385170056118401884d70912001403688ad0c11001635286570c3a01641b78005081e0a3c11b81f705da11aa02cc6a522da369422940319e9e1a9432b83ff000a46ec3e484b511fe083a016c227005600c40ce802d070601b41b38059115a3cf202cc095006204b408e85630d1204bc0d0802b08c219c41e482fd043e08a2016c059030e00b4018811d23ea11448d5913280b300c4244802d033a06848c3802b2862025402c855b290a08f420f40598c4650c42f48839023601641bd806d101501661a58137045a0e0c03687b2805b00c408e802d0bf6068401582b71d3a30d40908004806301bc02c803100ea00b6656802c80f3193c1fd80e3036d01d602c895f0109016623094710a2e4e6c7b2805900ea12041e24075805601bc02c801706e21184a3883a1277612f428b939b1eca02a497b83bf00a6104c0db8b6b09d60794098932b0b7e17a427f85890a3601d423e86970fe21ccc03c88290a764ab202cc4611c7602b430080950056414c02c8dbb006a06648999287000901e62a08d7a80df461c015943100de00ac03685172736461c7b28367115a3cf499680790c0202b474490b11d26414a03cc02b06ce1184a38829d078a0334029900f11be5132037c517273601b48c38f652862257c037877f036d01be0cf825f243a14fa02cd2e5057500b60e7944a801b0d9c006402b821201bc03c944700b21a342308671005a00ac0518249024a0e5ca3885010bd20362051c383145e02f203ec50108a100ae016810900de01e402c868d08c219c4028884d22be049495781871b4a01f43bf802a80fb19c4346805900f201bc016810900a2511c28b87f70bd100ae9c2806f00f2118428b92f70ce21a3402c810900a2457c0168125109a4abc015928d04920e644ba944700fa028c04086c701761714a15407d84be2c8413781b3065201f4a0c40d981b2063a051d0831fb643c487c80a321cd014602880bc805b01bc121802d2266118402c8671005a3aac346806f00f228241e28517092613ec0728b40805b01bc23086a925ee04540c0802d006202f413a826f04c9060632f868d285206240c094a483131a9432f868d285240f442a8181864202f413a85b8822b1aa403780590d1a11841ed81150312123208ac109022a52a405e411588c201bc35492f700f20f14a1486a500b21a3408a903d030206262508b2101790606230806f0d524bdc32f80590d1a123c11a8190822b118426b91dd23660b54829410980f2016423090af09b6395c08483db022a1a943549429207a123490884351411045685784610ce216a49d54109a15e19c442e915d0d52477a037d18700dd03362b8947081331a343388099109902167b2845080df01e402c868d08c219c404286a70c0217ec42680cd044a04242b2839300dd042613580cd810a18042fd807908c201643538671019a3aac5048450819b01e404294470bf65102051c0dd0f1502160c080bd1869) (q (ReplayFast.packedGroup 6 0x10f40f182f501723a640f3877a801337040048f5101230fbc00340099b8200fc04881330cde19b413880010262001c2f483ed1e9216246e08f1901be3d5432a849b09423d342648e53088e072c00480e3058e3cec05584831df904ce1c180ed1b82001c22c83ed05dd04c633786510c9a19b48634091812237047a0812f87c6001a048c66f0cda04b413f85af012104b6337866d042104ae79f84351bf503ce039812101e504a61f883ed1ef1049e7b983ef1f45049601f803d1d89048609087b71b9904861f083e91b91047635686ab0ce637747568fa302be05643ee80971cd102ae0558e52820f3d0407ec3e9000d0096337866d004902ae6e081591d31024641c8f50809f19c402784a100ad022e02e87a0804b0d4479d400781164c5c00387f3000e005c54b40078b12001c31183f51eae00940459233011600949f58451000f022c2c480fd0cda179c72f8a9b280a001c0554025804a02440338d8c81230bfc94880258d5e1a9c045802501224d3c2ff8601020e344408e93171a0904762e1808b126a12f4099860d21160e0c66481e519b209042718cf28123009400b83cb277e00960458aad012204742e1801701164c5c00c86250049047608e862f011624d425e931707ea0e0c0f2824109ba33e208ec091023a022c98b8bb70cfe48bc310411da45e0492048c6af0d4e022c90085bf01224d3c2e185df06fa0d2c08e8121182a3034092c67d0c410486048837d0696022c35386af269e48042ef85c30b7e005c1a08b2b21962c8a08ec0170249024600b8a4a8117022c03385ec81170244090811d08fa02c43f487b5004e049c8aa86770f8a019c5258253000a022a048c121023a11f405887e90f6a009c09386770f8a019c1a08a4b04a60014048412780ce049694783ca824304740338a4b09ca041a08ecc1300ce4f5a08dc067151503de26280f6822b21142598ff682232e2c57b8c331852278c33d92348217019c2c341098a1a5162080c44d016302c404092b700ce00ac3a440fd80ce292a07bc4cb002102c607e80b10cf2020495b80f7197a0d1408040f781fa020434b92b701ee052417541018102019c9aa40fd8a4a03de0408697256e351a028c66300a23afa074c6510cde268a017c02f2451039601791da81c700bc4f940d9805e0b32067c02f12850336017930a819700bc8be40bf805e1afa05dc02f0df502be01792e2814700bc39c40a1805e49fa04cc02f0edd025601791c880af015c7a4409198060764602408f84be0e0c0ab80bd17824d3c018408d996e04a464b408b8e7a02261d38508810b019c93a407f9876019c3e7407580d61002038cb4b068230ca037c0670ee901ae1a4839a80b3019c55e4057814a38b2020c15f00820704761834706b5011e8ae80eb04c100d605f809c805f00d40338071005d00d61a2802f805e00d402b8027008e01ac91588a2808f00bc0138047006a01641c080750216263a023c057005e01640238381114619ec01a85b2808f011c035c02f006a042c02b8978808f08b4017803500d601fc023406b810a00bc01a805900ae25c41c0810b1329015e033808500ae223c01784e50f95015e0178027005e13940448e730bc6022c047806b00ae2234804406b8bee178c980802f09ca01bc048808f1392478403590ce8113178c01780910116009c0658ac708461e9480f4085805e00d404280b10d26174c5d6802f006a021434985d30b8e081c033887106321c22042c02f0cee02140338896810b0d04017867711b501be017805900de0e0403380851106106c36a4085805e01640378381010a00bc272872880df019c01a802f02160252023d2a7040d00d601a80890fd2019c023806e811319bc3f48795011a02440448067068219bc017868f022e02bc3f4834101f2106c3ca808d0122225c27a86a110f9022646988db0bee02bc05984f50d4222f201ac059006a1fa401783810e9e02244518979118a02340478dc2811302243f4874f0132019c046808f10ce225c6e1886881331fa43a283410141025644b834111b502260448067105a0d0441a40898692019c83f4035805e016404a803500f3149400f4035812a02643f487b5012a00d4023c7c51b9601e201ac047005e0204044808d0122022c5c98acb233608ec1168e770ade081c2a9803520d6068480a40358d1619cc07f879d006902662b3808d0116023c41a8341105a2e4c565919b0b76401c0d09066812b019c3f48095013201e2050c70b1bf222ca04cc7c5005e023c7788e250bae081a04ac06700dd02161a088c480eb3d7c7228dca805f00bc03a407d821e004203cc17d119d01d603387c710da01c619f886880df23141a0888280b322ac1a0806710d9011e048808b011e1a9406780471bea01c47054047819e47ec35280ad008e1b2ca224047819e3b1c048808f1c9a3c243b5924b1e2100be0178059126a139c27180170412144c0238091011e01bc35280cf0a3a164c038d287024101be2f893ea805f00bc038807511ae00bc0388075068201ba03ac0671e4601d403c807d126a0d0426c88b680fb24d426c887880f317c449a84bd011a02440478dbf0f021e641d0872500f20f2c6e58897110617d422f820680f302440468dbf0f2e1e149b58341100d01d643e8341117901c60178967128224d425e801709b23c8c0808011102a) (ReplayFast.packedGroup 6 0x1aac35681e9082a00242758531140e0af402f925b1c11017e03d815100c610f48a88773010e252c05d8a290b9637940ba81bd1bd5017620a800f001219343298f2b0892108c21a80df1f26383401c84b7265e13ac34e915080874ba415c400f801e3a647a6805f1b8200243378671000e010c02e844907823cfc1f184a11e81017600381c11e32037c03186ad0cde19b433886ab006205ac2508147142205747a083e31e7e0f0421184150256281c7a2852b057a3c543724043800e003c6e086ad0cde19b43388f490aa20fb41f380311e7e3d040458184801f00246e0805f00863c6433786710e563d2400383ed07ce0fc479f8f41002a0f043d18415089204ac75e800f02c5010e1c1866f0cda19c40038043006211242a783c100ba3d22021c3830d5a1aac021816f02ba02947a4405f8c9a194c25a80071b82017c1f7803f00123d3433686711ca63c647a881cb0c763d54162844700d2054441f80aa80d33c6406f80cc80bf150c6e086ad0cde19c43558e531e323cfc41d838d078244446fd87d9082a3af40ae82ab02a901761f68f3e8087059c1c14009801216fc021400b8cde19b441c826b01ea001c74480270cde19b411188b906a20d9c7608f1d053e3c02004c00b00121ab4337866d000e01a404c85e90b1201746de8dd51b62017c6e483df1b9a167c2d28de11b6a524c053860b0e4e368c754809301ce287c22a8dd1082a253c6dc82d522921a7c2a8405f9b6237546de80070d5a19bc33686710d560f0421a841503d20aec6d1805f0556100c22587db0dd207f477b80d329260b646da405d801201a400380b901423b441f68ec519ea017442540a18cde19b40048069013217a42c480b90b4a167c00580a1018e33d441d805d014a03b471440c7800e002c034866f0cda002404c85e90b1202e42cf85a501420fb407b8ee52926485436c80ca8143018c7958fa71dde037c16281130c161c9c77b8e0d1d52039c50f883b08aa3e4c7b98415129e110478580a103723aea05cc007020e04747a440999bba3b5c7d18015023901a6004866f0cda47ac05c80690a36002c6e080f5001202641c182771d7a3a6478c88851eaa288416c803d01ba07041628585131602ac06640999e663b5c75692d71f6612841628447013239a205cc00b001216843ef4069801602e4034800b001219bc33680c705ba0b5416c845904f615142f48ed31e5e3bcc7d78f0f0b12182c3aa8e0f0bd6287c7cb40b980120a04510827680d303d41c18f4d03c20db2005cdc10016010e0048280801701a4021800b001202e406c80f502f6221406b40d98cda19c406c854f22a50366442800701ae05442d080db01b23c940718f6c81b3036478e8e951e6e393c22282d10131036603183550db2038c7ac8e9f1efa111406c40e38cde19c41e0843506aa1b6c30a803d050a37fc6ba8dea81af19b433884e90a8a150a05cc66f0cda001c03480430016162435686710ce6035c274854f094202e458c80fb270e06cc5e68a21024a0f8c0718f20824b3c947ae8ea328fa381205cc0430942001c05c80db87c63d0205cc0430cda19c406b84e90a9e02e479f40d7800e01a401e8043001600240a8816f02d622142d080b91e820f8c7ac8f211efa3a7c0df802e817319bc33883c1086a2012034c0430016002433786710ce63ae476b8ec10586001c0348ec907c63b141e08423086a3b346f7843d0172391c04b8e1f01ae05440b79033037e3a3206bc66d0ce213a424e854f1da6010474640b99d720b0c337867303920c4c81991191c3d01a675c80df0cda19c42d28eb30942391c30c815902a220fc746404381ae002400381071e92001c004866f0ce204746de8dc51b9a0b0c03483df1b920f042118435082a37446d1843d0086036c15580b9037e07346d686bd1bb10476003866f0cda19c435583ed07ce3db479283c1086a105415d8e0505560bd40a887da820f36c476483e71da103de6de83ed1e41035e06b800a81db388c3058ff681c73b943058e0281af002444240cb8cda19c41f683551efa134426388e91ab5029e22c8451014e039c02f8f2b1dde182c706405f800e19c407b822e802b1ab43558007025233d402e80a50fb9002e004800b00be04746ee8f331dae3d9c7d580df058600f40e68007002a3e8c065812922863e2a00acf331bba002476b82c30a9e3ab400a8e6f09423e6c734843f013100567568ddd00123b5c01e8f8b002a0492065c3e70886032a02fc0090d56017c15d80d581ce116203dc0df01ae37da02fc1fb0016188c33780090cda0a5c22c80d501da039c2f48ddd1e663d9c7d98fab1d5a0a9c03182c3039a111c02f400b8d7a04747998ddd00123b5c06f8f6701c63de40838ead024a002c370923b026209ea005c07b0016126c09341319e663d9c8208289128a3c4a092c1bf1e660b0c06f8f8b01e601ec06586e1088a48ec7d99041207e3c4a08ec66f0cda17a2083c1251b92012c6d840e38cde19b48a185e900123b5c7b38f8b0d7a00566ee803d1e660b0c75681bf002a10f47cd884728fa384a00acddd1e66037c06580150199017e1bb8094802b0f9c08e40098012370479f805f002a09c47a88cf5020d00560048f3f1b82018c78c80df0cde19c43398001058209fc3d186b90262001c8888f41082a108c09583e7002a3d1401c8f49053a)))) (q (q (ReplayFast.packedGroup 6 0x1d69ef800680c3396c0034025804a0182029c5390c6618dc22382c500a501c6261810f0ae50026004857e80df0024350406d80121db2035c00908dd01a6004889880bf00249fb405d801203fa02cc0090561015e00486b080ab00249ea403385ee2d1a018c10f08f60c12008c01109ca461c0038067004e00c402483cb004213440198748809300c40338027048e19ec1a0869306921fbc36883b8806300c41e340438e92192498c823e806314f4008c06d002e0e040088586803b464c4484011808614941c08011003a29a494b8049068202cc056801723261fc439984670a82003c0f280050211004600380430a4a0e040088bdd1af619ec26586950fd21e0c9db8d2d000e28dc09e80051a9d004600480430a4a0e0433b80550bf64edc3509297001e00c45159235000a004202ac52508a1014e29c85410286070404a404f9032285c1868a2a80930e043bc40438702005c0038adf16d219ec0218b650ba601248f187ef0da20bda021c01707021c8c00380170702010c07c804900622da2021c007002e0e0456f804308922cca024c4d10996008473c80f8808700242fd93b70d42008400784d122421fa43c18005218a2cfa018c0090bf6119c350800f801e00c4037400f801e012420a804308a1003e7b7800e809301240078519009e1d949f1404f802e01d2024c01702d9010e7bf800e80630d14042400f8062003c0339275161100c6933800f80ce00c4038852500fe00c4033804300d6003a021c07f070202c43f887330fde1c443f487450f6a02040338059009203e4027822d14d2010a027c06700fe0e0405887e90f6a0302021c043165d012603f838101621fa43da8081009208b41a08f5f186d012603f838101621fc439987ef0e221fa43a287b501020164534834101663064021c20d000d00c603f84e500ce01d2012c5cf000d00561d48006801f294400f8b4a8017019c5b44009800e002c00780090cde19c47aa8f19058a00547a083e507be3d4479f803104ea0f043178ebd082a48640954015801203ac01280070016005479f83eb1ea209d478c8ebd0012002c1f58f5104e6000410a8151097a19bc32686550cda19c435586532756013c02b8e53096a05cc12d83831e76078475d82b51dfa01b414f8ac307522ad2012c00b097a002442c80568017003c00486ab0016009431f82751e9205c41398f550002128402185971e81009600580090d5a3d240b8825f187a03d40db400b9e92002c00780090d56009431f80eb293d009602480090caa035c0bc827307064eac1b380248063003c01840498936002e029805d0092002402a838302fe003c355863f001203ac33786510c9a19b47a888390b6a09bc005845480a7003c35580490c7e0024356866f0cda3d247a88e53187a03d40b4815d02a63a62024c0090092014c023854280a7002413a805d00a63af202ec00902ee3d22029c00900a601560bc8f4880a70024041805300ba054413980071e32003c35686ab1eaa394c7a68f3f02ba000474c82c500ca072c223804b01e2085407080cf015e02fc38083a280a70024356805322b206da029c66f0cda01242f4862f001e3e9c7958e631f423834162844700ca072c2c840498b12002413a800f04e6010c0418f491d7a3d547298f4d1e3200048ac84470396039474c40438012097c75e8f190002182c6fd403180121934336827301d1003e007800900623d440758f748063003c3368031000e0024356866f0ce21aac0218f4107ca0f847a48f3f187a193c0b883c102ba3a64729841502563e1c6d4852a8087003c3368031000e3c6400486ad0d56005479f83eb1e9230f424d817902e203ac360815d1e9a3a6472984530c5e012407081c100ca03c47c384150e0e1c349228615247614ac6fd84291e8a1d841c4843f1e7602fc6cd82130d963bf200ac0090cde19c4913400f801203ac0078f190cde19b422a801504ea04b42f48ebd1e8209cc2c480010c16524c6fd812b0e5e287c1c3876729463d1200ac6710cde1aac356800901d6003c22a81e9082a001c29a86510c9a19b47a88839002a3cfc0958053031633d40a88f410b720f9416d8f4901a630f407a81b902ba166474c40158cda003c3378f5110720024075800707c20fac7a08f490b5e137c9e1400f8cde19b4338863b0892001c7a883c11e7e009c40f4009801e010c0038dc107da4ca4004400f808612f4338866d001e001c6e083e700be23dc00a81190305005602180071b820fc432684bd0ce2194c00783e700be12dc00a80a507da01547198e29086a450c3d191770b1203b442740558086001c6e0800f07ce017c1f6864d097a19c43368653096e19cc70d83490c860154758405f89563d0202ac6ab00aa42ea021c0431b810176337867126b5010e007804309363d22021c007001e146c337866d0ce201741e081210086017c40f854524de050202fc66f0ce24c2202ec00700ba036c003804301e619c400780090cda3c847b6854501be18ec2748f7d093a054416284451cb2350473e800f00be380c0cf81a102f5017e35686ab01361b3421d405d882a003c337866d0ce219cc02e8f851e4a151421a84e91c0a054417a829d05560324764405d8012112402e8435001e19b433884e90cde0b4c356805f132e4f9202fc43500f6108c336867109d20544007849d0cde) (q (ReplayFast.packedGroup 6 0x2c4a046c0271619022e0138b168113009c4fc4087804e32ea042c0271521020e0138ca88103009c661407f804e32da03ec027197901d600a908a80e33dbc002406ba2ba011493d405d8cca2c6400286990aea017202ad07b1f8204bc83c404f80ce009c62d402d804e00b2026d08f211a04bc7e24049802a0fe2021c5e5000900d69028004804f0e0c1028209004e1162019c04908da040c25d40319e460012013d3b7000a011449a852509ed009628f8042801f0014342851b0a3e12ec0078e6f0125008e03e80f880334c5c0024017955a0012008ca3d0a3e28b2005c00500160f02006c5df0009002e0ca8450800b0114033804f000a005c00c807f0a4a0d0405980230066009c005870b063220ac018806b0152013403a855f001e010c28d8093001a0152005c01900164edc01a400b80160d04013801100620eac00c8525006602cc03884c3246e003c3c387830e3e1ea420c853907ee146c0294011801601fc1a08033002e0094008407f85fe013a03dc061205900160338004808b019c113804480eb147c042937480df43a409790f2803f007c19e40619f6e04bc81740538086024a028c0670ce9005e0338016800f0f84003404d897e001a024c4eb2351003e286800e808711a4007402b8cae014200bc01700dd007e2b380d0800b001400b8116800b007c002800f00a6149407c802b0021001600280490d4a142c3008056800b0014005807b000d001600f8043002e014c08b8525063201ac0028e1b0a4a03e4002804d0abe146ca018daf105602a402ace150dad010e00785ff003e010c07c805301060152022c005009d010e385804900ea0014021402b90a20124385802b0086147c030800a80572144024851f000e00ac022867f0d9e4ed42df9343026a002a03dc5cf003e0e9c85b801080f34af40338017802e014a00cc06700a5005e9db8017003200d2005c00b00f501be0058c6280d7002c363405380160eda027c00b09e1013600588948093002c59c404580162b9a021c00b168900ce0058c668063002c6114027801630ba011c00b11b1007e0058b7c8023002c008401d8b8a001a008cc5f00ce05f2006cdaf001d002e00684e50016113a006c0790017007c005800d0215002e00580b10fde1b44006868f00461584033804280170044005400d80160044015800b808a139403c8049008a002c00f852506c6020c006851914d201fc11680270d2e1fa43f786d1003a00c46a78d4b26c2352200ec0490a4a007c51b8a2b016a28c2006c01f009214941b18371009a003404080b1003a013c519401d801a1494026806b003e01241b18045053a02c43f887330fde1b44040801f0166230c0198c4e801b149400f804906c600743f8873300ce1a3c0068053053614e2035c3410015014e024800b00ce007c1a08110809b012403380190099012602284e500160d141a0801f276e2fda022c04506220124005404580ce011404085cc808b091c058800b0682019c029806b0fde1b44022853d26c21922035c0670e910116005801f14ed002e0338045001613943a4404580d6019c06180448017019c0358045003e1d4c005806f01f213048c987ef0da2019c01382f680f3007c08d406f80d6007c0058067008a007c1e586070be60da41a592a306e62c32035c06b276e019c00c802080d7019c00f806b0a7a2bda035c067003e0cfc58684e506862922029c3cb069229ea026c68f013a0d0401040339c82014a00fc033000a007a019c47d006602c43f487830f6a0204035813907561ebc0ad810d0c820c0c8cd804c80d701ac037807901621fbc3688081183e30849b08c2480d700cc03780b10fce448c3f487c500f201ac04386770112022c19f8c8712420ccc269408b867e3212044c0b10fd202041d581d900ce0132043c06b010e0cfc660408780d601e404080b10fd21ed42b39155067e0232035c079006601ac05887e90f6a02040438f5f1ba608b456583411675021e05887e90f6a02040448d39045a056a035c07900de00cc05887e90f6a02040438089045a0d04060815b2336043400f823b17260bcc04080b10fd21ed4116856f0aa61e0c69a8923020234bc345806b001e47a42928d2281132b2c0be4087806602c43f487b5257e001a019c06700de02c43f786d10102291c01980b10fde1b44040806f00ce291c1a08c3126c230aa037c08701621fa43c1800700de003c14c802c80df01bc00f4087800e007c05887e9010201e40338087045a11d404483411509021e2fd82bb276e14940474079800e021c23e80b10fd2020400f807906820014a068c2b075211d203cc47d01621fa43e28557003e02043da8f5f045a01e2043c06708fa02c43f487b5018208b43e283cb003e155c040807995f6455200fc01f00f2019c1a783ca803f113c1c080b10fd21ed40408f5f045a2b2c0438095003e022c52f4087889e0e0404080b10fd21ed47af822d1596021c00c8095003e4edc05a89a6812b1494227408780f2021c0339412810f01e4043809514f5021e22780790702020405887ef0da218cc0438607011502561a08086812713fc007408b86822a02043c44f00ce01e452f83cb070202c43f786d101024d8203cc079089d02161d2800681071a9c19d838306fa51844ad820e80ff17e402b407b98a20d0403d406f8bf601ba03dc06716cd) (ReplayFast.packedGroup 5 0x1b6c30a86d9245a007c012849d082a018c04f80b508a210c42118053086a1cdc0fd862b082a02cc80c9015003640740e08011071618d46d94025882a02d405980672096417c82b805d086a40842958ff8804301cc36980dd086a015200fc073016a02cc022800d0622019c3be917f0276015481280ef198900560068311016a005424e9059004641ec06e917f02b21e4200ac015001a445406684511ef600aa00ac00d222a43bc03980b501660114033802121e61614011907b004a4384016801f003a4e1c00a807a803f02d40e080dd00e602cc0228067008201849c7801e805b01e4228401f8006018c20a8069013e1b9405182bd05960a5485e4015a1c2000c020815f003a005400f4025804641ec05a80b3008a019c58c83c1086a40bc0209012804702d4059800d023e02e2010d0ef0042438404890f10c760742010c0b501660114006806716320f0421a84330e6a40bc80981e9008241ec08f80cb24b10076808812f2025006e2c2845901ce407200bc275018d005621b843900ad003e0068273018d003600280b5006a005400780b3002e003400d814f020a02f48c0806c803702d405891f4802f003c05a8171016247d489f801b0061003e0078015808600d2007c0b501660114016800f0156030c00e8019002a022404d80750131005603380c5001f01c403380170246008400b801d0156030c0228019016a12f403381eb001e14ec3d487830046157c5e28bd7002a2b82011c0b5097a019c5e48ae517b6005600a92368043005c00e8019016a12f433f8353004207ac0078e708043005c03380710245005e05580c300e2011400c80b5097a019c01680170152027401180490105005e022802d003a02ac0618019016a12f4012810f001e013c00b808701420d242aa8085249e0084053404f816a12f4033855f019100960338093011a023c00a84af0eed0086022807100ce1464012401d80fa0d14028807d00e202d40338b69003a02cc010401d803a155402780b5097a019c0228b47002a15b43a68e4080a301f400c805080fb006405580c300fa011401680b5016612f40338095011601fc040810f009100960cd80ad28b229a2007c025001d034e87390e101fa3f42018c031029d034603380c08057010c12540059efe0012013c027005503360ca80048197009c85840c9804e11fa063d2010009030e8ca80048183009c2b540bb804e4a0205cc0271bd102d649a80048167138400240b189ba0012057c687000902ae34280048153009c65240a7804e321a052c02706d502860138cb2813b009c651409b804e27da04cc02713f902560138a008127009c587408f804e))) (q (ReplayFast.packedGroup 4 0x19c93d8edb00b600a402f814b08da21948e5800b1cca07840524009801202f4002845100d20342004c0b501660034007804500ce07d43798009000a097c011880508a1002e1cc915c8013000c0048fc5016a003424d84a1000602cc1888067228601ac8ae838500123f447de8fd91f6e012c03281cb01e204fc38380bf042a085c00092db1f95002605a80b3008d000e0068079000602d48ae804500ce02cc93d84a100e603d405b40038012003405780c3007200fc01e803b006e000c05a80b3008a019c228800b086a1ad47fe8f7b271e058458c400b800601cc05a80b3008a019c069807b009a0074021938f035a016408a4009801a005409780fd0046004400d81590016415c0a6802d00ce0024060400b804601140058435084610c400f800300e602d40598067243a0174127401f801a02bc05a8067093a053404b8053006606ba00dc023000601cc05a80b3008a0034057806700aa420c00584230862017483e921d093a0534840805309da00cc8314011804601cc00680af0186114420a802100ee1b6c30a801100aa10d404f8ffa8023003400180b5002a04bc07e8023015e030c228802100ee1b6c30a86d9245a007c012849d03f618ac008806f21ca070401790d08023003400180b5002a04bc07e8023015e030c228802100ee) (q (ReplayFast.packedGroup 2 0x18ac7e68fc1019e3f72000c003001a002c7db80050622008c2288fc1082a14640008fd1084610d400f8fb506b23ef2000c00300463f0400281fb1f9a03843158fdd058a3f4c222800f0012001c7ed82710002004c05d890d1f9e06fc6db400f8016001401180d5035d002e05a80b3001a00241168027008a) (ReplayFast.packedGroup 1 0x388019001a002400b8003001a002c7db8005016a0c4400084a1093639bc7de8fd91faa019407881cb027e10fc92280f503f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39609 : (runProg 6 (evenMask 217) (s39609,get4 s39609 0) p39609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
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
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h88 h92 h93 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s39609 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R (R Z6961 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u78 Z796 78),(R Z4837 u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1888,(R (R Z5520 u93 93) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6068,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u84 Z179 84),Z4288,(R (R Z7450 u28 28) u92 92),(R u84 Z179 84)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R Z5234 u93 93) u127 127),(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5602,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6268,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4471 u100 100),(R (R Z7768 u28 28) u92 92),(R u65 Z422 65)⟩,⟨(R u30 Z1293 30),(R (R Z5339 u93 93) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2344,(R Z5696 u100 100),Z2344,Z2344⟩,⟨Z3415,Z6458,Z3415,Z3415⟩⟩,⟨⟨(R Z596 u92 92),Z4699,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z5419 u93 93) u100 100),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨Z2608,(R Z5852 u127 127),Z2608,Z2608⟩,⟨Z3707,Z6630,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4031,(R (R Z7043 u28 28) u92 92),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z4864 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5539 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2858,Z6116,Z2858,Z2858⟩⟩,⟨⟨Z270,Z4344,(R (R Z7590 u28 28) u92 92),Z270⟩,⟨(R u30 Z1078 30),(R Z5253 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2224 107),(R Z5631 u127 127),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3121 u92 92),Z6320,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u78 Z478 78),Z4535,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1384,(R Z5357 u100 100),Z1384,Z1384⟩,⟨Z2411,Z5732,Z2411,Z2411⟩,⟨Z3489,(R Z6502 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z683 78),(R Z4772 u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨Z2646,(R Z5872 u127 127),Z2646,Z2646⟩,⟨Z3754,Z6690,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4211,Z7156,(R u1 Z40 1)⟩,⟨(R u84 Z901 84),Z4901,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1993 7),(R Z5567 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6168,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4396 u93 93),(R (R Z7650 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5300,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2254,(R (R Z5649 u117 117) u127 127),Z2254,Z2254⟩,⟨Z3320,Z6366,Z3320,Z3320⟩⟩,⟨⟨Z522,Z4623,Z522,Z522⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5378 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5770 u117 117),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3547,(R (R Z6542 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R Z4795 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u100 100),(R Z5463 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2667,(R (R Z5990 u28 28) u92 92),Z2667,Z2667⟩,⟨Z3789,(R (R Z6783 u28 28) u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,Z4247,Z7275,Z88⟩,⟨Z943,(R Z5208 u93 93),Z943,Z943⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2959 121),Z6212,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4422 u100 100),(R (R Z7741 u28 28) u92 92),(R u7 Z342 7)⟩,⟨Z1197,Z5322,Z1197,Z1197⟩,⟨(R u107 Z2278 107),(R Z5680 u100 100),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3357,(R (R Z6412 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z559,Z4662,Z559,Z559⟩,⟨Z1584,Z5403,Z1584,Z1584⟩,⟨(R u121 Z2547 121),(R Z5787 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z6580,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z751 71),(R Z4819 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z5500,Z1821,Z1821⟩,⟨Z2703,Z6026,Z2703,Z2703⟩,⟨Z3835,Z6859,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3996 u93 93),Z6980,(R u1 Z12 1)⟩,⟨(R u78 Z800 78),(R Z4842 u100 100),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1902,(R (R Z5525 u93 93) u100 100),Z1902,Z1902⟩,⟨Z2828,Z6078,Z2828,Z2828⟩⟩,⟨⟨Z194,(R Z4298 u117 117),Z7510,Z194⟩,⟨Z1034,Z5240,Z1034,Z1034⟩,⟨Z2177,(R Z5607 u127 127),Z2177,Z2177⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6288,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4486 u100 100),Z7796,(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5344,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2380 126),(R Z5700 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z6472,Z3425,Z3425⟩⟩,⟨⟨Z615,(R Z4707 u127 127),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z5857 u117 117),Z2613,Z2613⟩,⟨Z3713,Z6644,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4046 u127 127),(R (R Z7097 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4882 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1954 104),(R Z5545 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6126 u88 88),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4369 u93 93),(R (R Z7595 u28 28) u92 92),(R u78 Z290 78)⟩,⟨(R u30 Z1087 30),(R (R Z5257 u100 100) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 Z2230 107),Z5635,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3198 126),Z6336,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z482,(R Z4552 u127 127),Z482,Z482⟩,⟨(R Z1389 u92 92),(R Z5361 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2426 u43 43),Z5740,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3501,(R Z6512 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z691 78),Z4778,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1726,Z5441,Z1726,Z1726⟩,⟨Z2655,Z5964,Z2655,Z2655⟩,⟨Z3759,Z6700,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4223,(R (R Z7178 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z5195,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z2070 104),(R (R Z5571 u93 93) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2947 57),Z6180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4403 u93 93),Z7659,(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5305,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2258,(R (R Z5659 u100 100) u117 117),Z2258,Z2258⟩,⟨Z3325,Z6374,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z529 107),Z4632,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5390,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u104 Z2489 104),(R Z5775 u117 117),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3572,(R (R Z6554 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R Z4799 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,Z5470,Z1763,Z1763⟩,⟨Z2672,Z5998,Z2672,Z2672⟩,⟨Z3806,Z6814,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4259 u93 93),(R (R Z7353 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z5221 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5587 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2963 121),Z6226,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4432,(R (R Z7747 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5326 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2294 u100 100),(R Z5684 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3375,Z6422,Z3375,Z3375⟩⟩,⟨⟨Z574,(R Z4670 u127 127),Z574,Z574⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5407 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2570,(R Z5827 u127 127),Z2570,Z2570⟩,⟨Z3653,Z6596,Z3653,Z3653⟩⟩,⟨⟨Z776,(R Z4823 u93 93),Z776,Z776⟩,⟨Z1828,(R (R Z5505 u117 117) u127 127),Z1828,Z1828⟩,⟨(R Z2713 u100 100),Z6040,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3859,Z6866,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R (R Z6993 u28 28) u92 92),(R u1 Z16 1)⟩,⟨Z809,(R Z4847 u100 100),Z809,Z809⟩,⟨(R Z1922 u117 117),(R (R Z5529 u93 93) u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2834,Z6092,Z2834,Z2834⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4304,(R (R Z7527 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5244,Z1047,Z1047⟩,⟨Z2186,(R Z5613 u117 117),Z2186,Z2186⟩,⟨(R (R Z3092 u58 58) u64 64),Z6300,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4495 u100 100),Z7812,(R Z461 u14 14)⟩,⟨Z1341,(R Z5348 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z6484,Z3441,Z3441⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4720 u117 117) u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1694 65),(R Z5428 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,(R Z5861 u127 127),Z2625,Z2625⟩,⟨Z3732,Z6652,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R (R Z7133 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R Z4890 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z1961 104),(R (R Z5550 u93 93) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2885,Z6136,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4376 u93 93) u100 100),Z7628,(R u7 Z304 7)⟩,⟨Z1121,Z5266,Z1121,Z1121⟩,⟨(R u107 Z2236 107),(R Z5639 u117 117),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6348,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z486,Z4568,Z486,Z486⟩,⟨Z1393,Z5366,Z1393,Z1393⟩,⟨(R u107 Z2440 107),Z5744,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,(R Z6524 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4786,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1736,(R Z5446 u100 100),Z1736,Z1736⟩,⟨Z2659,Z5974,Z2659,Z2659⟩,⟨Z3763,Z6708,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4231,Z7220,(R u65 Z64 65)⟩,⟨Z909,Z5200,Z909,Z909⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5575 u93 93),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2951 121),(R Z6192 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4408 u93 93) u117 117),(R (R (R Z7689 u28 28) u88 88) u92 92),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5312 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2262,(R Z5664 u100 100),Z2262,Z2262⟩,⟨Z3335,Z6386,Z3335,Z3335⟩⟩,⟨⟨Z546,Z4644,Z546,Z546⟩,⟨Z1557,Z5395,Z1557,Z1557⟩,⟨(R Z2503 u128 128),(R Z5779 u117 117),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3609,(R (R Z6562 u28 28) u92 92),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z736 71),Z4807,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),(R Z5490 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2680,Z6006,Z2680,Z2680⟩,⟨Z3824,(R (R Z6840 u28 28) u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4267 u100 100),Z7384,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),(R Z5225 u93 93),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2128 121),(R Z5592 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6240,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4448,(R (R Z7752 u28 28) u92 92),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5330 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5688 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z6436,Z3382,Z3382⟩⟩,⟨⟨Z581,Z4683,Z581,Z581⟩,⟨Z1606,(R Z5411 u127 127),Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5832 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3663,Z6608,Z3663,Z3663⟩⟩,⟨⟨(R Z782 u14 14),Z4827,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1838,(R Z5511 u93 93),Z1838,Z1838⟩,⟨(R (R Z2743 u54 54) u61 61),Z6048,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3863,Z6879,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4025,(R (R Z6998 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4857,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5534 u93 93),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2839,Z6104,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4316 u93 93),(R (R (R Z7578 u28 28) u88 88) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5248 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2219 107),Z5625,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3105,(R (R Z6310 u28 28) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z470,Z4516,Z7830,Z470⟩,⟨(R Z1365 u28 28),(R Z5352 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5710,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3469,(R (R (R Z6494 u28 28) u88 88) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z632 78),(R Z4732 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1701 65),Z5432,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z5866,Z2633,Z2633⟩,⟨Z3738,Z6664,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,Z7149,(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z4895,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1966 104),(R Z5563 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2907 104),Z6148,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4384 u93 93),(R (R Z7643 u28 28) u92 92),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R Z5288 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2240 107),(R Z5643 u117 117),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6358 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4580,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1461,Z5371,Z1461,Z1461⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5749 u117 117) u127 127),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3524,(R Z6532 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z705,Z4791,Z705,Z705⟩,⟨Z1755,(R Z5451 u100 100),Z1755,Z1755⟩,⟨Z2663,Z5982,Z2663,Z2663⟩,⟨Z3780,Z6741,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4239 u117 117),(R (R Z7250 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z928,(R Z5204 u117 117),Z928,Z928⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5579 u93 93),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z2955 121),Z6202,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u93 93),(R (R Z7733 u28 28) u92 92),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5316,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2271 107),(R (R Z5668 u100 100) u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3351,Z6400,Z3351,Z3351⟩⟩,⟨⟨Z551,Z4654,Z551,Z551⟩,⟨Z1574,(R Z5399 u117 117),Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z5783 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z6570,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4814 u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1791 u43 43),(R Z5495 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u84 Z2696 84),Z6018,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3829,(R (R Z6845 u28 28) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z163,Z4275,(R (R Z7445 u28 28) u92 92),Z163⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z5230 u93 93),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5596 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R (R Z6256 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4457,(R (R Z7757 u28 28) u92 92),(R u1 Z402 1)⟩,⟨(R u121 Z1276 121),(R Z5335 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,(R (R Z5692 u100 100) u127 127),Z2332,Z2332⟩,⟨Z3388,Z6448,Z3388,Z3388⟩⟩,⟨⟨Z590,(R Z4691 u127 127),Z590,Z590⟩,⟨(R u30 Z1620 30),Z5415,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2598,Z5841,Z2598,Z2598⟩,⟨Z3671,Z6622,Z3671,Z3671⟩⟩,⟨⟨(R u78 Z788 78),Z4833,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1873,(R Z5516 u93 93),Z1873,Z1873⟩,⟨(R u126 Z2812 126),(R Z6060 u88 88),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3875,(R (R Z6907 u28 28) u92 92),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,Z6964,(R u1 Z6 1)⟩,⟨(R u78 Z797 78),(R Z4838 u100 100),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1893,(R (R Z5521 u93 93) u100 100),Z1893,Z1893⟩,⟨Z2825,Z6070,Z2825,Z2825⟩⟩,⟨⟨(R u84 Z181 84),Z4291,(R (R Z7451 u28 28) u92 92),(R u84 Z181 84)⟩,⟨Z1023,(R Z5235 u100 100),Z1023,Z1023⟩,⟨Z2164,Z5603,Z2164,Z2164⟩,⟨(R u121 Z3046 121),Z6272,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u100 100),Z7774,(R u65 Z424 65)⟩,⟨(R u30 Z1305 30),(R Z5340 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2345,(R (R Z5697 u100 100) u127 127),Z2345,Z2345⟩,⟨Z3420,Z6460,Z3420,Z3420⟩⟩,⟨⟨(R Z597 u92 92),Z4700,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5420 u93 93),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2610,Z5854,Z2610,Z2610⟩,⟨Z3708,Z6632,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4040,Z7049,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4865,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1951 104),(R Z5540 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6118,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z287 78),Z4347,(R (R Z7591 u28 28) u92 92),(R u78 Z287 78)⟩,⟨Z1079,(R (R Z5254 u100 100) u117 117),Z1079,Z1079⟩,⟨(R u107 Z2225 107),Z5632,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6322,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4540 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1385,(R Z5358 u100 100),Z1385,Z1385⟩,⟨Z2415,(R Z5734 u117 117),Z2415,Z2415⟩,⟨Z3491,(R Z6504 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u78 Z685 78),Z4774,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1714,Z5438,Z1714,Z1714⟩,⟨Z2647,Z5954,Z2647,Z2647⟩,⟨Z3756,Z6694,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4213,Z7167,(R u1 Z41 1)⟩,⟨(R u84 Z902 84),(R Z4903 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1995 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),Z6172,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4397 u93 93),Z7652,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2255,(R Z5651 u127 127),Z2255,Z2255⟩,⟨Z3321,Z6368,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z523 107),Z4624,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5379,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2482 104),Z5771,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3548,(R (R Z6544 u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),Z4796,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u100 100),Z5466,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2668,(R (R Z5992 u28 28) u92 92),Z2668,Z2668⟩,⟨Z3801,Z6789,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4248,(R (R Z7297 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z5209,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2115 121),(R Z5584 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2960 121),Z6218,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4423 u100 100),(R (R Z7744 u28 28) u92 92),(R u71 Z361 71)⟩,⟨Z1198,(R Z5323 u117 117),Z1198,Z1198⟩,⟨Z2280,(R Z5681 u100 100),Z2280,Z2280⟩,⟨Z3359,Z6416,Z3359,Z3359⟩⟩,⟨⟨Z561,Z4664,Z561,Z561⟩,⟨Z1585,(R Z5404 u117 117),Z1585,Z1585⟩,⟨(R u121 Z2548 121),(R Z5788 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z6588,Z3647,Z3647⟩⟩,⟨⟨Z754,(R Z4820 u93 93),Z754,Z754⟩,⟨Z1822,Z5501,Z1822,Z1822⟩,⟨(R u84 Z2705 84),Z6028,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3837,Z6860,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4002 u100 100),(R (R (R Z6982 u28 28) u88 88) u92 92),(R u1 Z13 1)⟩,⟨Z801,(R Z4843 u100 100),Z801,Z801⟩,⟨(R Z1919 u103 103),(R (R Z5526 u93 93) u100 100),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2829,Z6080,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4299 u117 117),(R Z7520 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,Z5241,Z1041,Z1041⟩,⟨Z2180,Z5610,Z2180,Z2180⟩,⟨(R u121 Z3059 121),Z6292,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R Z4488 u100 100),Z7799,Z436⟩,⟨(R (R Z1337 u92 92) u94 94),Z5345,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2382 126),(R (R Z5701 u100 100) u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z6478,Z3427,Z3427⟩⟩,⟨⟨Z618,(R Z4709 u117 117),Z618,Z618⟩,⟨(R u1 Z1672 1),(R Z5425 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z5858 u117 117),Z2619,Z2619⟩,⟨Z3725,Z6646,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4048 u127 127),(R (R Z7128 u28 28) u92 92),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4883,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R (R Z5547 u93 93) u117 117),Z1957,Z1957⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6128 u88 88),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z292,(R Z4371 u93 93),(R (R Z7596 u28 28) u92 92),Z292⟩,⟨Z1088,Z5262,Z1088,Z1088⟩,⟨(R u107 Z2233 107),Z5636,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3204 126),Z6340,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4560,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1390 u92 92),(R (R Z5362 u100 100) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2427 u43 43),Z5741,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3503,(R Z6518 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z693 78),Z4782,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1729,(R Z5442 u127 127),Z1729,Z1729⟩,⟨Z2656,Z5968,Z2656,Z2656⟩,⟨Z3760,Z6702,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R (R Z7192 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z5196 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z2071 104),(R Z5572 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6184,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),Z7661,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5306 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2259,(R Z5660 u100 100),Z2259,Z2259⟩,⟨Z3326,Z6376,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z535 107),(R Z4633 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨(R u104 Z2491 104),Z5776,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3575,(R (R Z6556 u28 28) u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),Z4800,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),Z5471,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2674,Z6000,Z2674,Z2674⟩,⟨Z3808,(R (R Z6819 u28 28) u92 92),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4260 u93 93),(R (R Z7356 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R Z5222 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5588 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2964 121),Z6228,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4444,(R (R Z7748 u28 28) u92 92),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1206,(R Z5327 u93 93),Z1206,Z1206⟩,⟨Z2295,(R Z5685 u100 100),Z2295,Z2295⟩,⟨Z3376,Z6424,Z3376,Z3376⟩⟩,⟨⟨Z576,Z4674,Z576,Z576⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5408 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2576,(R Z5828 u117 117),Z2576,Z2576⟩,⟨Z3654,Z6600,Z3654,Z3654⟩⟩,⟨⟨Z777,(R Z4824 u93 93),Z777,Z777⟩,⟨Z1832,(R Z5508 u127 127),Z1832,Z1832⟩,⟨Z2735,Z6042,Z2735,Z2735⟩,⟨Z3860,Z6867,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R (R Z6994 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z811,(R (R Z4848 u100 100) u127 127),Z811,Z811⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5530 u93 93) u100 100),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨Z2836,Z6094,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4307,(R (R Z7529 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5245,Z1049,Z1049⟩,⟨Z2187,Z5614,Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6304,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4496 u100 100),Z7813,(R Z462 u14 14)⟩,⟨Z1358,Z5349,Z1358,Z1358⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5705 u100 100),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3443,Z6486,Z3443,Z3443⟩⟩,⟨⟨Z625,Z4724,Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z5429 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,(R Z5862 u127 127),Z2626,Z2626⟩,⟨Z3733,Z6658,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4197 u93 93),(R (R Z7135 u28 28) u92 92),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z4891,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z1962 104),(R Z5560 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6138,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4379 u93 93),Z7629,(R u7 Z305 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5270,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u107 Z2237 107),Z5640,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3231,Z6350,Z3231,Z3231⟩⟩,⟨⟨Z490,Z4570,Z490,Z490⟩,⟨(R u30 Z1449 30),Z5367,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5746 u127 127),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3519,(R Z6526 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4787 u100 100),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1743,(R Z5447 u100 100),Z1743,Z1743⟩,⟨Z2660,Z5976,Z2660,Z2660⟩,⟨Z3775,Z6710,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4232,Z7232,(R u65 Z65 65)⟩,⟨Z910,Z5201,Z910,Z910⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R (R Z5576 u93 93) u127 127),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z2952 121),(R (R Z6194 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4411 u93 93),(R (R (R Z7693 u28 28) u88 88) u92 92),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1167 71),(R Z5313 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2264 u43 43),(R Z5665 u100 100),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3337,Z6390,Z3337,Z3337⟩⟩,⟨⟨Z547,(R Z4648 u127 127),Z547,Z547⟩,⟨Z1560,(R Z5396 u127 127),Z1560,Z1560⟩,⟨Z2507,Z5780,Z2507,Z2507⟩,⟨Z3610,(R (R Z6564 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),Z4811,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨Z2683,Z6008,Z2683,Z2683⟩,⟨Z3826,(R (R Z6841 u28 28) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,(R Z4268 u100 100),(R (R Z7413 u28 28) u92 92),Z141⟩,⟨(R u84 Z1006 84),(R Z5227 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2136,(R Z5593 u100 100),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6244,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4453 u117 117),(R (R Z7753 u28 28) u92 92),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5332 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5689 u100 100) u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z6438,Z3384,Z3384⟩⟩,⟨⟨Z583,Z4684,Z583,Z583⟩,⟨(R u30 Z1608 30),(R Z5412 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5833 u117 117),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3665,Z6614,Z3665,Z3665⟩⟩,⟨⟨Z783,Z4828,Z783,Z783⟩,⟨(R Z1839 u40 40),(R Z5513 u93 93),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6052,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3864,Z6880,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R (R Z6999 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4861,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5535 u93 93),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2848,Z6108,Z2848,Z2848⟩⟩,⟨⟨Z247,Z4319,(R Z7587 u88 88),Z247⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5250 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2220 107),Z5626,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3118 u128 128),(R (R Z6312 u28 28) u92 92),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z4524,Z7851,(R u78 Z472 78)⟩,⟨Z1378,(R Z5353 u100 100),Z1378,Z1378⟩,⟨Z2401,(R Z5713 u117 117),Z2401,Z2401⟩,⟨Z3470,(R (R (R Z6496 u28 28) u88 88) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R Z651 u93 93),Z4768,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,(R Z5868 u127 127),Z2634,Z2634⟩,⟨Z3739,Z6666,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4204,Z7150,(R u1 Z37 1)⟩,⟨Z895,Z4896,Z895,Z895⟩,⟨Z1975,(R Z5564 u93 93),Z1975,Z1975⟩,⟨(R u104 Z2910 104),Z6160,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4390 u93 93),(R (R Z7644 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5291 u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u107 Z2241 107),Z5644,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6360 u88 88),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),Z4582,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1464,(R Z5372 u127 127),Z1464,Z1464⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5764 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3525,(R (R Z6534 u28 28) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z707 7),Z4792,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,(R Z5452 u100 100),Z1756,Z1756⟩,⟨Z2664,Z5984,Z2664,Z2664⟩,⟨Z3782,Z6744,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u117 117),(R (R Z7253 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z5205,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2083,(R (R Z5580 u93 93) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2956 121),Z6204,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4419 u93 93) u127 127),(R (R Z7734 u28 28) u92 92),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5319,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2272 107),(R Z5669 u100 100),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3352,Z6404,Z3352,Z3352⟩⟩,⟨⟨Z553,Z4655,Z553,Z553⟩,⟨Z1577,Z5400,Z1577,Z1577⟩,⟨(R u121 Z2535 121),(R Z5784 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,Z6572,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z746 71),(R Z4815 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),Z5496,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2697,Z6020,Z2697,Z2697⟩,⟨Z3830,(R (R Z6846 u28 28) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4276,(R (R Z7446 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5231 u93 93) u117 117),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5597 u100 100) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),Z6260,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4460,(R (R Z7763 u28 28) u92 92),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5336 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,(R Z5693 u100 100),Z2334,Z2334⟩,⟨Z3390,(R Z6452 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R Z593 u92 92),(R Z4692 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5416 u127 127),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2602,(R Z5842 u127 127),Z2602,Z2602⟩,⟨Z3672,Z6624,Z3672,Z3672⟩⟩,⟨⟨Z790,(R Z4834 u117 117),Z790,Z790⟩,⟨Z1874,(R (R Z5517 u93 93) u117 117),Z1874,Z1874⟩,⟨(R u126 Z2813 126),(R (R Z6062 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3880,(R (R Z6936 u28 28) u92 92),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3895,Z6965,(R u1 Z7 1)⟩,⟨(R u78 Z798 78),(R Z4839 u100 100),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1894,(R (R Z5522 u93 93) u100 100),Z1894,Z1894⟩,⟨Z2826,Z6074,Z2826,Z2826⟩⟩,⟨⟨(R u84 Z184 84),Z4292,(R (R Z7491 u28 28) u92 92),(R u84 Z184 84)⟩,⟨Z1027,Z5236,Z1027,Z1027⟩,⟨Z2173,(R Z5604 u117 117),Z2173,Z2173⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6280,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4476 u100 100),Z7775,(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5341,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2346,(R (R Z5698 u100 100) u117 117),Z2346,Z2346⟩,⟨Z3422,Z6464,Z3422,Z3422⟩⟩,⟨⟨(R Z598 u92 92),Z4702,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1659,(R Z5421 u93 93),Z1659,Z1659⟩,⟨Z2611,Z5855,Z2611,Z2611⟩,⟨Z3710,Z6638,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4042,(R (R Z7072 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4866,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1952 104),(R (R Z5541 u93 93) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6120,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z288 78),Z4364,(R (R Z7593 u28 28) u92 92),(R u78 Z288 78)⟩,⟨(R u30 Z1081 30),(R Z5255 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 Z2226 107),Z5633,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6324,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z480,Z4543,Z480,Z480⟩,⟨Z1386,(R (R Z5359 u100 100) u117 117),Z1386,Z1386⟩,⟨Z2417,Z5736,Z2417,Z2417⟩,⟨Z3498,(R Z6506 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z687 78),Z4776,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1723,(R Z5439 u117 117),Z1723,Z1723⟩,⟨Z2649,Z5956,Z2649,Z2649⟩,⟨Z3757,Z6696,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4215,Z7168,(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z5193,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1996 7),(R Z5569 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6176,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4399 u93 93),Z7654,(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5303 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,(R Z5652 u127 127),Z2256,Z2256⟩,⟨Z3322,Z6370,Z3322,Z3322⟩⟩,⟨⟨Z525,Z4628,Z525,Z525⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5380,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u104 Z2485 104),Z5772,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3550,(R (R Z6546 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),Z4797,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u100 100),Z5468,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2669,Z5994,Z2669,Z2669⟩,⟨Z3803,(R (R Z6796 u28 28) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4252 u127 127),(R (R Z7322 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z5210 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2117 121),(R (R Z5585 u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),Z6220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4424 u100 100),(R (R Z7745 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z5324,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2281,(R Z5682 u100 100),Z2281,Z2281⟩,⟨Z3372,Z6418,Z3372,Z3372⟩⟩,⟨⟨Z564,Z4666,Z564,Z564⟩,⟨(R Z1600 u93 93),Z5405,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2556 u117 117),(R Z5819 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3649,Z6592,Z3649,Z3649⟩⟩,⟨⟨Z758,(R Z4821 u93 93),Z758,Z758⟩,⟨Z1826,(R Z5502 u127 127),Z1826,Z1826⟩,⟨(R u84 Z2707 84),Z6034,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3854,Z6861,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4004 u100 100),(R Z6990 u88 88),(R u1 Z14 1)⟩,⟨Z803,(R (R Z4845 u100 100) u117 117),Z803,Z803⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5527 u93 93) u100 100),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2830,Z6086,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4300 u117 117),(R (R Z7523 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5242,Z1044,Z1044⟩,⟨Z2183,Z5611,Z2183,Z2183⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6294,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z440,(R Z4492 u100 100),Z7800,Z440⟩,⟨(R Z1339 u94 94),Z5346,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z5702 u100 100) u117 117),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3428,Z6480,Z3428,Z3428⟩⟩,⟨⟨(R Z620 u14 14),(R Z4716 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1689 65),(R Z5426 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2620,(R (R Z5859 u117 117) u127 127),Z2620,Z2620⟩,⟨Z3727,Z6648,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4191,(R (R Z7129 u28 28) u92 92),(R u65 Z30 65)⟩,⟨Z864,Z4884,Z864,Z864⟩,⟨Z1959,(R Z5548 u93 93),Z1959,Z1959⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z6130 u28 28) u92 92),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4372 u93 93),Z7605,(R u78 Z293 78)⟩,⟨(R u30 Z1090 30),Z5263,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 Z2234 107),(R Z5637 u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3205 126),Z6342,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4562,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1391 u92 92),Z5363,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u107 Z2428 107),(R Z5742 u127 127),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,(R Z6520 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z696 78),Z4784,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1734,(R Z5443 u100 100),Z1734,Z1734⟩,⟨Z2657,Z5970,Z2657,Z2657⟩,⟨Z3761,Z6704,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4227,Z7198,(R u65 Z62 65)⟩,⟨Z907,Z5197,Z907,Z907⟩,⟨(R u104 Z2072 104),(R (R Z5573 u93 93) u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2949 121),Z6188,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4405 u93 93) u117 117),Z7674,(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2260,(R Z5661 u100 100),Z2260,Z2260⟩,⟨Z3328,Z6378,Z3328,Z3328⟩⟩,⟨⟨(R u107 Z538 107),(R Z4636 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1554,(R Z5393 u117 117),Z1554,Z1554⟩,⟨(R u104 Z2495 104),Z5777,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3579,(R (R Z6558 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z4801 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5487 u127 127),Z1765,Z1765⟩,⟨Z2677,Z6002,Z2677,Z2677⟩,⟨Z3821,(R (R (R Z6829 u28 28) u88 88) u92 92),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4263,(R (R Z7358 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R Z5223 u93 93) u100 100),Z969,Z969⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5590 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6232,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4445,(R (R Z7750 u28 28) u92 92),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1207 u20 20),(R (R Z5328 u93 93) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2310,(R (R Z5686 u100 100) u127 127),Z2310,Z2310⟩,⟨Z3378,Z6428,Z3378,Z3378⟩⟩,⟨⟨Z577,Z4675,Z577,Z577⟩,⟨(R Z1604 u127 127),Z5409,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5829,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3656,Z6602,Z3656,Z3656⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4825 u93 93) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1833,(R (R Z5509 u93 93) u100 100),Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),Z6044,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z6870,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4023,(R (R Z6995 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4849,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1924,Z1924⟩,⟨Z2837,Z6096,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4308,(R (R Z7568 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5246 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2188,Z5615,Z2188,Z2188⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6306 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4504 u100 100),Z7827,(R u78 Z467 78)⟩,⟨(R Z1363 u28 28),Z5350,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2391 126),(R (R Z5706 u100 100) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z6488,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z626 78),(R Z4727 u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1698 65),(R (R Z5430 u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2631,(R Z5863 u117 117),Z2631,Z2631⟩,⟨Z3735,Z6660,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4199 u93 93),Z7145,(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z4892,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1963 104),(R Z5561 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6142,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4380 u93 93),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u7 Z306 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5275,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u107 Z2238 107),Z5641,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6352,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4571,Z493,Z493⟩,⟨(R u30 Z1450 30),Z5368,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2454,(R Z5747 u117 117),Z2454,Z2454⟩,⟨Z3521,(R Z6528 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4788,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1744,(R Z5448 u100 100),Z1744,Z1744⟩,⟨Z2661,Z5978,Z2661,Z2661⟩,⟨Z3776,(R (R Z6721 u28 28) u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4235,(R (R Z7248 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z915,Z5202,Z915,Z915⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R (R Z5577 u93 93) u117 117),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z2953 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4412 u93 93),(R (R (R Z7695 u28 28) u88 88) u92 92),Z334⟩,⟨(R u71 Z1169 71),Z5314,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2266 u43 43),(R Z5666 u100 100),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3339,Z6392,Z3339,Z3339⟩⟩,⟨⟨Z548,Z4650,Z548,Z548⟩,⟨Z1564,Z5397,Z1564,Z1564⟩,⟨(R u57 Z2509 57),Z5781,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R (R Z6566 u28 28) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),(R Z4812 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1789 u43 43),(R Z5493 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2693,Z6014,Z2693,Z2693⟩,⟨Z3827,(R (R Z6842 u28 28) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z159,Z4271,(R (R (R Z7434 u28 28) u88 88) u92 92),Z159⟩,⟨(R u84 Z1012 84),(R Z5228 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2140,(R (R Z5594 u100 100) u117 117),Z2140,Z2140⟩,⟨Z3018,Z6248,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4455 u117 117),(R (R Z7755 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5333 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5690 u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,Z6440,Z3385,Z3385⟩⟩,⟨⟨Z585,Z4686,Z585,Z585⟩,⟨(R u30 Z1609 30),(R Z5413 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2589,(R (R Z5834 u117 117) u127 127),Z2589,Z2589⟩,⟨Z3668,Z6616,Z3668,Z3668⟩⟩,⟨⟨(R u78 Z785 78),Z4830,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1844 u40 40),(R Z5514 u93 93),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2745 u61 61),Z6056,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3866,Z6881,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R (R Z7000 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4862,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5537 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2850,Z6112,Z2850,Z2850⟩⟩,⟨⟨(R Z268 u14 14),(R Z4324 u100 100),(R (R Z7588 u28 28) u92 92),(R Z268 u14 14)⟩,⟨Z1076,(R Z5251 u100 100),Z1076,Z1076⟩,⟨(R u107 Z2222 107),(R Z5628 u117 117),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6316,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u78 Z473 78),Z4528,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1379,(R Z5355 u100 100),Z1379,Z1379⟩,⟨Z2403,Z5715,Z2403,Z2403⟩,⟨Z3471,(R Z6498 u88 88),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z679 78),(R Z4770 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1704 65),Z5435,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,(R Z5869 u117 117),Z2635,Z2635⟩,⟨Z3752,Z6668,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4207 u100 100),Z7154,(R u1 Z38 1)⟩,⟨Z897,(R Z4897 u127 127),Z897,Z897⟩,⟨(R u7 Z1990 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2916 104),Z6162,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4391 u93 93),(R (R Z7645 u28 28) u92 92),(R u7 Z316 7)⟩,⟨Z1129,Z5296,Z1129,Z1129⟩,⟨Z2242,(R Z5646 u127 127),Z2242,Z2242⟩,⟨Z3318,(R (R Z6362 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z518 u43 43),Z4584,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1473 u61 61),Z5375,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5767 u127 127),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3545,(R (R Z6536 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),Z4793,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1757,(R (R Z5453 u100 100) u127 127),Z1757,Z1757⟩,⟨Z2665,(R Z5986 u88 88),Z2665,Z2665⟩,⟨Z3784,(R (R Z6754 u28 28) u92 92),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4243,(R (R Z7254 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z5206,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2089 57),(R (R Z5581 u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z6206,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4420 u93 93) u127 127),(R (R Z7737 u28 28) u92 92),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5320,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2274 107),(R Z5670 u100 100),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3353,(R Z6408 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z555,(R Z4658 u117 117),Z555,Z555⟩,⟨Z1578,Z5401,Z1578,Z1578⟩,⟨(R u121 Z2541 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z6574,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),(R Z4816 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5498 u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u84 Z2699 84),Z6022,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3831,(R (R Z6847 u28 28) u92 92),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4283,(R (R Z7447 u28 28) u92 92),(R Z165 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5232 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2160 u58 58),Z5598,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3029 57),Z6262,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4464,(R (R Z7764 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R Z1282 u93 93),(R Z5337 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2336,(R (R Z5694 u100 100) u117 117),Z2336,Z2336⟩,⟨Z3412,(R (R Z6454 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z594,(R Z4693 u117 117),Z594,Z594⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z5417 u127 127),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2605,(R Z5848 u117 117),Z2605,Z2605⟩,⟨Z3675,Z6626,Z3675,Z3675⟩⟩,⟨⟨Z791,Z4835,Z791,Z791⟩,⟨Z1879,(R Z5518 u93 93),Z1879,Z1879⟩,⟨(R u126 Z2815 126),(R (R Z6064 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R (R Z6949 u28 28) u92 92),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3995 u93 93),(R (R Z6972 u28 28) u92 92),(R u1 Z10 1)⟩,⟨(R u78 Z799 78),(R Z4841 u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1897,(R (R Z5524 u93 93) u100 100),Z1897,Z1897⟩,⟨Z2827,Z6076,Z2827,Z2827⟩⟩,⟨⟨(R Z189 u100 100),Z4295,(R (R Z7502 u28 28) u92 92),(R Z189 u100 100)⟩,⟨Z1032,Z5237,Z1032,Z1032⟩,⟨Z2175,Z5605,Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z6284,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4483 u100 100),Z7785,(R u65 Z430 65)⟩,⟨Z1322,Z5342,Z1322,Z1322⟩,⟨(R u126 Z2377 126),(R Z5699 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6468,Z3424,Z3424⟩⟩,⟨⟨Z599,Z4703,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5423 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2612,(R Z5856 u127 127),Z2612,Z2612⟩,⟨Z3712,Z6642,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4044,Z7078,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4867 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1953 104),(R Z5544 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6124,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z289,(R Z4367 u127 127),(R (R Z7594 u28 28) u92 92),Z289⟩,⟨Z1082,(R Z5256 u100 100),Z1082,Z1082⟩,⟨(R u107 Z2228 107),(R Z5634 u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3197 126),Z6328,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z481,Z4548,Z481,Z481⟩,⟨(R Z1388 u92 92),(R Z5360 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2423 u43 43),Z5738,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,(R Z6508 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z689 78),Z4777,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1724,Z5440,Z1724,Z1724⟩,⟨Z2651,Z5960,Z2651,Z2651⟩,⟨Z3758,Z6698,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4216,Z7170,(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R Z5194 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1997 7),(R Z5570 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6178,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4400 u93 93),Z7658,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5304,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2257,(R Z5655 u100 100),Z2257,Z2257⟩,⟨Z3323,Z6372,Z3323,Z3323⟩⟩,⟨⟨(R u107 Z526 107),Z4631,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5381 u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2487,(R Z5773 u127 127),Z2487,Z2487⟩,⟨Z3564,(R (R Z6548 u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),(R Z4798 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u100 100),(R Z5469 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2671,Z5996,Z2671,Z2671⟩,⟨Z3805,(R (R Z6808 u28 28) u92 92),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4255,(R (R Z7333 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z5218 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2119 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z6224,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4429,(R (R Z7746 u28 28) u92 92),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1204 u20 20),Z5325,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2287,(R (R Z5683 u100 100) u117 117),Z2287,Z2287⟩,⟨Z3373,Z6420,Z3373,Z3373⟩⟩,⟨⟨Z573,Z4667,Z573,Z573⟩,⟨(R (R Z1601 u93 93) u127 127),Z5406,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,(R Z5824 u117 117),Z2560,Z2560⟩,⟨Z3651,Z6594,Z3651,Z3651⟩⟩,⟨⟨Z764,(R (R Z4822 u93 93) u117 117),Z764,Z764⟩,⟨Z1827,(R Z5503 u117 117),Z1827,Z1827⟩,⟨(R u84 Z2710 84),Z6036,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3858,Z6865,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4010,(R (R Z6992 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z804,(R Z4846 u100 100),Z804,Z804⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2833,Z6090,Z2833,Z2833⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4303,(R (R Z7524 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5243 u117 117),Z1046,Z1046⟩,⟨Z2185,Z5612,Z2185,Z2185⟩,⟨Z3071,Z6296,Z3071,Z3071⟩⟩,⟨⟨Z456,(R Z4494 u100 100),Z7801,Z456⟩,⟨(R (R Z1340 u92 92) u94 94),Z5347,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2386 126),(R (R Z5703 u100 100) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3430,Z6482,Z3430,Z3430⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4719 u117 117) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1692 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z5860,Z2623,Z2623⟩,⟨Z3729,Z6650,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4192,(R (R Z7130 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z882,Z4887,Z882,Z882⟩,⟨Z1960,(R Z5549 u93 93),Z1960,Z1960⟩,⟨Z2878,(R (R Z6132 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z296,(R (R Z4374 u93 93) u100 100),Z7616,Z296⟩,⟨Z1108,Z5265,Z1108,Z1108⟩,⟨(R u107 Z2235 107),Z5638,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3207 126),Z6344,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z485 78),Z4564,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1392 u92 92),Z5365,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u107 Z2434 107),(R Z5743 u117 117),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,(R Z6522 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4785 u93 93),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1735,(R Z5444 u100 100),Z1735,Z1735⟩,⟨Z2658,Z5972,Z2658,Z2658⟩,⟨Z3762,Z6706,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4228,(R (R Z7217 u28 28) u92 92),(R u65 Z63 65)⟩,⟨Z908,Z5198,Z908,Z908⟩,⟨(R u104 Z2076 104),(R Z5574 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2950 121),(R Z6190 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4407 u93 93) u117 117),Z7676,(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5310,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2261,(R (R Z5662 u100 100) u127 127),Z2261,Z2261⟩,⟨Z3333,Z6380,Z3333,Z3333⟩⟩,⟨⟨Z540,Z4640,Z540,Z540⟩,⟨Z1555,Z5394,Z1555,Z1555⟩,⟨(R u104 Z2498 104),(R Z5778 u127 127),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3591,(R (R Z6560 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z733 71),Z4803,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,Z5488,Z1771,Z1771⟩,⟨Z2678,Z6004,Z2678,Z2678⟩,⟨Z3823,(R (R Z6839 u28 28) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4266 u100 100),(R (R Z7359 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R Z5224 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2126 121),(R Z5591 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6236,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4447,(R (R Z7751 u28 28) u92 92),Z387⟩,⟨(R u57 Z1239 57),(R Z5329 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,(R Z5687 u100 100),Z2313,Z2313⟩,⟨Z3380,Z6434,Z3380,Z3380⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨(R (R Z1605 u93 93) u127 127),Z5410,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5831 u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3661,Z6604,Z3661,Z3661⟩⟩,⟨⟨(R Z780 u14 14),(R Z4826 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1834,(R Z5510 u93 93),Z1834,Z1834⟩,⟨(R (R Z2741 u54 54) u61 61),Z6046,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,Z6878,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R (R Z6997 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4853,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1931,(R Z5532 u93 93),Z1931,Z1931⟩,⟨Z2838,Z6100,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4311 u127 127),Z7572,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5247 u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u107 Z2217 107),(R Z5616 u127 127),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6308 u88 88),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z469,(R Z4506 u100 100),Z7828,Z469⟩,⟨(R Z1364 u28 28),(R Z5351 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5707 u100 100) u127 127),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3449,Z6492,Z3449,Z3449⟩⟩,⟨⟨(R u78 Z629 78),(R Z4728 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u65 Z1700 65),(R Z5431 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z5864 u117 117),Z2632,Z2632⟩,⟨Z3737,Z6662,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,(R Z4200 u93 93),Z7148,Z35⟩,⟨(R u84 Z892 84),(R Z4893 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1965 104),(R (R Z5562 u93 93) u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6144,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4383 u93 93),(R Z7641 u88 88),(R u7 Z310 7)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5287,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u107 Z2239 107),(R Z5642 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6356,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z514,Z4577,Z514,Z514⟩,⟨(R u30 Z1455 30),Z5370,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2461,(R Z5748 u117 117),Z2461,Z2461⟩,⟨Z3522,(R Z6530 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4789,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1746,(R Z5449 u100 100),Z1746,Z1746⟩,⟨Z2662,Z5980,Z2662,Z2662⟩,⟨Z3778,(R (R Z6738 u28 28) u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4236,(R (R Z7249 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z917,Z5203,Z917,Z917⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5578 u93 93),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2954 121),Z6200,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4415 u93 93),(R Z7729 u88 88),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5315 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2269 107),(R Z5667 u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3341,Z6394,Z3341,Z3341⟩⟩,⟨⟨Z550,Z4652,Z550,Z550⟩,⟨Z1566,Z5398,Z1566,Z1566⟩,⟨(R u57 Z2512 57),(R Z5782 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R (R Z6568 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z742 71),(R Z4813 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u43 43),Z5494,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2694,Z6016,Z2694,Z2694⟩,⟨Z3828,(R (R Z6844 u28 28) u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4272,(R (R Z7444 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z5229 u93 93),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,⟨Z2151,(R Z5595 u100 100),Z2151,Z2151⟩,⟨(R u57 Z3019 57),(R Z6252 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4456 u117 117),(R (R Z7756 u28 28) u92 92),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),(R Z5334 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5691 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,Z6444,Z3386,Z3386⟩⟩,⟨⟨Z587,Z4688,Z587,Z587⟩,⟨Z1614,(R (R Z5414 u117 117) u127 127),Z1614,Z1614⟩,⟨Z2596,(R Z5836 u127 127),Z2596,Z2596⟩,⟨Z3670,Z6620,Z3670,Z3670⟩⟩,⟨⟨(R u78 Z787 78),Z4832,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1871,(R Z5515 u93 93),Z1871,Z1871⟩,⟨(R u126 Z2809 126),(R Z6058 u88 88),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3868,(R (R Z6891 u28 28) u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,Z7025,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4863,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5538 u93 93) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2851,Z6114,Z2851,Z2851⟩⟩,⟨⟨(R Z269 u14 14),Z4332,(R (R Z7589 u28 28) u92 92),(R Z269 u14 14)⟩,⟨Z1077,(R Z5252 u100 100),Z1077,Z1077⟩,⟨(R u107 Z2223 107),Z5629,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6318,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z476,Z4531,Z476,Z476⟩,⟨Z1381,(R Z5356 u100 100),Z1381,Z1381⟩,⟨Z2404,(R Z5728 u117 117),Z2404,Z2404⟩,⟨Z3472,(R Z6500 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z680 78),Z4771,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1706,Z5436,Z1706,Z1706⟩,⟨Z2645,(R (R Z5871 u117 117) u127 127),Z2645,Z2645⟩,⟨Z3753,Z6672,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4208 u100 100),Z7155,(R u1 Z39 1)⟩,⟨Z899,(R Z4899 u117 117),Z899,Z899⟩,⟨(R u7 Z1992 7),(R Z5566 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u88 88) u128 128),Z6164,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4392 u93 93),(R (R Z7648 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5298,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,(R Z5647 u117 117),Z2253,Z2253⟩,⟨Z3319,(R (R Z6364 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),(R Z4588 u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5376,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5768,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3546,(R (R Z6538 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),Z4794,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1758,(R Z5460 u117 117),Z1758,Z1758⟩,⟨Z2666,(R Z5988 u88 88),Z2666,Z2666⟩,⟨Z3786,Z6760,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4244,(R (R Z7255 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R Z5207 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2093 57),(R (R Z5582 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2958 121),Z6208,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4421 u100 100),(R (R Z7740 u28 28) u92 92),(R u7 Z340 7)⟩,⟨(R Z1177 u88 88),Z5321,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u107 Z2275 107),(R (R Z5671 u100 100) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3355,(R (R Z6410 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z557,(R Z4660 u117 117),Z557,Z557⟩,⟨Z1579,(R Z5402 u127 127),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z5786,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z6576,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z749 71),(R Z4818 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,(R Z5499 u117 117),Z1820,Z1820⟩,⟨(R u84 Z2701 84),Z6024,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3833,Z6856,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4284,(R (R Z7449 u28 28) u92 92),(R Z166 u20 20)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z5233 u93 93),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5600,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z6264,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4467 u127 127),(R (R Z7765 u28 28) u92 92),(R u65 Z421 65)⟩,⟨Z1288,(R Z5338 u93 93),Z1288,Z1288⟩,⟨Z2342,(R Z5695 u100 100),Z2342,Z2342⟩,⟨Z3413,(R (R Z6456 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R Z595 u92 92),(R Z4695 u117 117),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5418 u93 93),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2607,Z5850,Z2607,Z2607⟩,⟨Z3677,Z6628,Z3677,Z3677⟩⟩,⟨⟨(R u78 Z795 78),Z4836,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1885,(R Z5519 u93 93),Z1885,Z1885⟩,⟨(R u126 Z2816 126),Z6066,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3882,Z6957,Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39609 ok39609)
