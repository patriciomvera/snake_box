import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s25137 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1117018060974129252) (lf 155659) (lf 155659)) (node (lf 1351106279510458404) (lf 9150548936441364922432) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916691) (lf 909811792090742810) (lf 14295916691) (lf 14295916691)) (lf 2007261)) (node (node (lf 1695889) (lf 126458065109076) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 1103463281961631756) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644776148) (lf 7453250308979743342630) (lf 16644776148) (lf 16644776148)) (lf 3440941)) (node (node (lf 120407194837147) (lf 94564442865708) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 6051252709085342334988) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542244) (lf 936856480001851454) (lf 195719848542244) (lf 195719848542244)) (lf 3457387)) (node (node (lf 2886000675) (lf 117654187327540) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 7231916391796985692180) (lf 44535388921925) (lf 44535388921925)) (lf 1648378493358686254) (lf 1035922481624170540))) (node (node (node (lf 1335435) (lf 105564659515436) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 963882476886474828) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 7231952427191074488352) (lf 121510330671253) (lf 121510330671253)) (lf 3383707)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1103483074916057126) (lf 1515577) (lf 1515577)) (node (lf 999920078253867162) (lf 7453367402570055188518) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244351)) (node (node (lf 1279039888305586188) (lf 8633941012189639344172) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125908377182403) (lf 6789167508031340363788) (lf 125908377182403) (lf 125908377182403)) (lf 13208400242012120989734) (lf 3473785)) (node (node (lf 55528894341157) (lf 864791190456238134) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 6051225692985136201750) (lf 114912724033677) (lf 114912724033677)) (lf 1941713) (lf 100064887046198))) (node (node (node (lf 1138699) (lf 15704342580) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 1026937269984690260) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 7305658340891777351716) (lf 122610110881943) (lf 122610110881943)) (lf 3162391)) (node (node (lf 46732801187861) (lf 85768349843484) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644571321) (lf 1103496271471706186) (lf 16644571321) (lf 16644571321)) (node (lf 12913148743045081579550) (lf 7674728333653995716650) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539277)) (node (node (lf 1302559) (lf 8486484153190006341676) (lf 1302559) (lf 1302559)) (node (lf 6912925767) (lf 6272586620770541846548) (lf 6912925767) (lf 6912925767)) (lf 16711999717) (lf 14228185172)) (node (node (lf 8486322024707295297670) (lf 981884780768084022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 7305739397988488773654) (lf 5302214727) (lf 5302214727)) (lf 2023651) (lf 954875280517398604))) (node (node (node (lf 95118293082253) (lf 136351925076026) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 9150639020528540401750) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 7305739405685070168100) (lf 53332287348821) (lf 53332287348821)) (lf 3277089)) (node (node (lf 10256777044239291965458) (lf 8486457122796149047324) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35738356228145) (lf 7969660049559096819724) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510288929) (lf 891813885987242040) (lf 6510288929) (lf 6510288929)) (lf 3318163)) (node (node (lf 14966579351) (lf 102261024309300) (lf 14966579351) (lf 14966579351)) (node (lf 729157) (lf 6493992585651732906004) (lf 729157) (lf 729157)) (lf 1062978719843958954) (lf 954848892238331932)) (node (node (lf 90068884532267569981440010) (lf 954865382027067450) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 7453205266386399789082) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 981902375839809622)))) (node (node (node (node (lf 548883) (lf 1117021359777448042) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 1026926274868412480) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043744303020015894674) (lf 7674755346455666966554) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16510730462)) (node (node (lf 1695879) (lf 125358687682646) (lf 1695879) (lf 1695879)) (node (lf 93696104703966975552176150) (lf 1103492969312894996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1558297154224275530) (lf 7969786164642314584102) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375413)) (node (node (lf 120409073868947) (lf 819749696624312364) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 7305631306099873546252) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 1071967769371164734) (lf 15369789637) (lf 15369789637)) (lf 3342703)) (node (node (lf 15235063971) (lf 1035947767908483124) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104516) (lf 7231952420594004721684) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16040943823) (lf 105562444922932))) (node (node (node (lf 1597603) (lf 11543511084) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 9150566957436944203852) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 909815090625626144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260685)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 1103492970789290026) (lf 4362543159) (lf 4362543159)) (node (lf 14832853205) (lf 7674737338654227218470) (lf 14832853205) (lf 14832853205)) (lf 3547567)) (node (node (lf 86322065875085) (lf 8486421102795223040044) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 7969759128750899150860) (lf 125908377182341) (lf 125908377182341)) (lf 16577847527) (lf 3219847)) (node (node (lf 125355869642914) (lf 918834385984782390) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 8191048005539336503318) (lf 130305886822541) (lf 130305886822541)) (lf 130857723101360) (lf 918836587893719098))) (node (node (node (lf 614411) (lf 112162400469046) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 8486529211176512684116) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631447) (lf 765702100767555620) (lf 122609976631447) (lf 122609976631447)) (lf 3293463)) (node (node (lf 117108525670533) (lf 7822239228152575868956) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629402) (lf 5682263784414951669772) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967070927) (lf 7305739412282139934768) (lf 14967070927) (lf 14967070927)) (lf 3391829)) (node (node (lf 6375612447) (lf 1053936877919010860) (lf 6375612447) (lf 6375612447)) (node (lf 963883583311200390) (lf 7453178241490100633620) (lf 963883583311200390) (lf 963883583311200390)) (lf 1925227) (lf 14630871130)) (node (node (lf 401447) (lf 1053942375477149750) (lf 401447) (lf 401447)) (node (lf 7449731143) (lf 7453367393773962166294) (lf 7449731143) (lf 7449731143)) (lf 1859763) (lf 1035940073810214988))) (node (node (node (lf 112711552835717) (lf 119859653066816) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 1117012562409160794) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 8781478931584518651940) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 963857191810515078) (lf 981870487116922908) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288670369) (lf 7231799293808627335180) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 7674728341350577111096) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 1297089471455674396) (lf 105559559241780) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 58829979623499) (lf 7969732111551181389844) (lf 58829979623499) (lf 58829979623499)) (lf 15906726093) (lf 1026906486276390940)) (node (node (lf 129205167038635) (lf 1053944574500405306) (lf 129205167038635) (lf 129205167038635)) (node (lf 1513262256791076940) (lf 6493992588950267789338) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 2023655) (lf 1026940571136852058)))) (node (node (node (node (lf 1138821) (lf 116558702215196) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 8486529200181396406336) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522515988) (lf 7453223284083444187168) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16510730462)) (node (node (lf 7600842271574581133446) (lf 14630518874) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 1103475378200330276) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350227) (lf 7453313359374526644262) (lf 122610379350227) (lf 122610379350227)) (lf 3506485)) (node (node (lf 8043618171440365453450) (lf 7822257251347178405932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 6125057699778824273932) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 7969930297422576746566) (lf 15906676901) (lf 15906676901)) (lf 3424627)) (node (node (lf 12013887651) (lf 128649974775860) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082885) (lf 909808493555859476) (lf 114912724082885) (lf 114912724082885)) (lf 16040943847) (lf 9060483124))) (node (node (node (lf 13221601413) (lf 12885426228) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1117004865827766348) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 7674737335355692335136) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 10403111059) (lf 774704904257503260) (lf 10403111059) (lf 10403111059)) (node (lf 66524816023605) (lf 134703730999358) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832803997) (lf 8191264187117543702566) (lf 14832803997) (lf 14832803997)) (lf 3490121)) (node (node (lf 121506840682645) (lf 954857685445673004) (lf 121506840682645) (lf 121506840682645)) (node (lf 1026937276495052932) (lf 7305739392490930634764) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577781927) (lf 11543863340)) (node (node (lf 125355869642884) (lf 954863183003811894) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898132620) (lf 6493992586751244533782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 811091) (lf 1053944576715079738))) (node (node (node (lf 1663115) (lf 12214599734) (lf 1663115) (lf 1663115)) (node (lf 12953460909) (lf 981902372954128470) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 6789194542823244169252) (lf 135804116066455) (lf 135804116066455)) (lf 3244315)) (node (node (lf 116558232961156) (lf 837755299040804892) (lf 116558232961156) (lf 116558232961156)) (node (lf 12550815898) (lf 6272559594774731063308) (lf 12550815898) (lf 12550815898)) (node (lf 1004422578034032798) (lf 7305793455477668479024) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539285)) (node (node (lf 4228112407) (lf 918834384642424884) (lf 4228112407) (lf 4228112407)) (node (lf 8486466157489704943750) (lf 6789122476433113088020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1630361895557480490) (lf 15301959780)) (node (node (lf 466993) (lf 7527136375461634375738) (lf 466993) (lf 466993)) (node (lf 14966989007) (lf 7674755344256643710998) (lf 14966989007) (lf 14966989007)) (lf 2007269) (lf 963886877818667092))) (node (node (node (lf 7527046280383705464964) (lf 128655746220096) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387139475112869924) (lf 1035953265466703968) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8120901717) (lf 7674728330355460833316) (lf 8120901717) (lf 8120901717)) (lf 3162411)) (node (node (lf 1269787) (lf 1116978477548699676) (lf 1269787) (lf 1269787)) (node (lf 106115221553312) (lf 6125012663782550487052) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789603) (lf 8191246182614638837816) (lf 15369789603) (lf 15369789603)) (lf 3539301)) (node (node (lf 88521290514576) (lf 963882476215304244) (lf 88521290514576) (lf 88521290514576)) (node (lf 120410282221763) (lf 7305658332095684329492) (lf 120410282221763) (lf 120410282221763)) (lf 1941677) (lf 918828891312324652)) (node (node (lf 8633913991695816810634) (lf 8486421113790339317824) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728595) (lf 7969741122048971030554) (lf 1728595) (lf 1728595)) (lf 16577781943) (lf 1117012563684425818)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 9150620994035402981440) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530437) (lf 7969741125347505913888) (lf 119311307530437) (lf 119311307530437)) (lf 3195139)) (node (node (lf 11879587985) (lf 15301640288) (lf 11879587985) (lf 11879587985)) (node (lf 1107986675685277862) (lf 1103490771363348516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245066955) (lf 8781478932684030279718) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 18143888236557) (lf 9150422824656682041388) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778691653) (lf 6789149493632830849036) (lf 6778691653) (lf 6778691653)) (lf 61029808136231) (lf 3375481)) (node (node (lf 3557072931) (lf 837769592691966006) (lf 3557072931) (lf 3557072931)) (node (lf 112713566560397) (lf 7674737328758622568468) (lf 112713566560397) (lf 112713566560397)) (lf 16040960177) (lf 136348502523956))) (node (node (node (lf 882795696851353733) (lf 14630469684) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 16040468655) (lf 8412679184486756958292) (lf 16040468655) (lf 16040468655)) (node (lf 122610110882003) (lf 6494001601647080685604) (lf 122610110882003) (lf 122610110882003)) (lf 3178773)) (node (node (lf 14161240211) (lf 918820090991247388) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 1103500669115629636) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034775) (lf 7969786166841337839658) (lf 53332690034775) (lf 53332690034775)) (lf 3391821)) (node (node (lf 990879889489084564) (lf 9150539918246993887276) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5302181955) (lf 7674728317161321299980) (lf 5302181955) (lf 5302181955)) (lf 135805726941383) (lf 12214951990)) (node (node (lf 819750800901554310) (lf 963870382258569270) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436465227) (lf 6789149499130388987926) (lf 5436465227) (lf 5436465227)) (lf 2023669) (lf 105562445185088))) (node (node (node (lf 1207006483456303114) (lf 12483035194) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 1466419) (lf 1053959967663194198) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 7453277329477995986980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490077)) (node (node (lf 47832446984211) (lf 9150449837458353291292) (lf 47832446984211) (lf 47832446984211)) (node (lf 11732417495893935505438) (lf 7231790286609372577804) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 7674737344151785357360) (lf 53332689952801) (lf 53332689952801)) (lf 3440987)) (node (node (lf 10805829783) (lf 1116992771199516724) (lf 10805829783) (lf 10805829783)) (node (lf 663623) (lf 7674566191972782178324) (lf 663623) (lf 663623)) (lf 129207851638955) (lf 16644104312)) (node (node (lf 32438613270563) (lf 8633941019886220738618) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714443) (lf 6272613645666841002010) (lf 16040714443) (lf 16040714443)) (lf 8121147479) (lf 1035944471856726100))) (node (node (node (lf 1187979) (lf 136353133035596) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1117019159478976608) (lf 1499191) (lf 1499191)) (node (lf 14564376788) (lf 7674755351953225105444) (lf 14564376788) (lf 14564376788)) (lf 3309867)) (node (node (lf 85232590957989897477251082) (lf 918828887084269612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5570617411) (lf 7305604284502109274124) (lf 5570617411) (lf 5570617411)) (node (lf 15772442787) (lf 7969930289725995352120) (lf 15772442787) (lf 15772442787)) (lf 3457383)) (node (node (lf 105563922071696) (lf 1117004865827602484) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478226456714) (lf 6494019607249497178132) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1957999) (lf 94567060471852)) (node (node (lf 26941055131685) (lf 8634031095177303195712) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 7674611231267590848538) (lf 6107619411) (lf 6107619411)) (lf 16712130745) (lf 128651921014880))))) (node (node (node (node (node (lf 286731) (lf 1117018061242564708) (lf 286731) (lf 286731)) (node (lf 1351104630041640972) (lf 981890278326222912) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698602707) (lf 7453367395972985421850) (lf 14698602707) (lf 14698602707)) (lf 1941725)) (node (node (lf 1302667) (lf 128657088397396) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 1103489670241091596) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 6789194543922755797030) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 102814874558611) (lf 1116987273641361452) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235326147) (lf 6272613637970259607564) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 909835981346619454) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307)) (node (node (lf 11208532131) (lf 1035945568885194804) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 7453277320681902964756) (lf 44535388921869) (lf 44535388921869)) (lf 13503516619794991923246) (lf 1053936880133685292))) (node (node (node (lf 1597579) (lf 116559775957036) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 8486466156383682871372) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 7305739403486046912544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178765)) (node (node (lf 1543675923) (lf 128658162139236) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 1103489671985922086) (lf 35737953558581) (lf 35737953558581)) (node (lf 999920078253801626) (lf 7674728331454972461094) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277119)) (node (node (lf 88521223397525) (lf 9150449846254446313516) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 7231889365801174908940) (lf 125908377247941) (lf 125908377247941)) (lf 16040911075) (lf 3506553)) (node (node (lf 125905692565667) (lf 8412580088802280210486) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301325) (lf 6125012669280108625942) (lf 121510062301325) (lf 121510062301325)) (lf 1941681) (lf 1116992772206690358))) (node (node (node (lf 106507) (lf 16643981364) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 1035944469373648980) (lf 4362477615) (lf 4362477615)) (node (lf 135804250415303) (lf 7453232293481722200100) (lf 135804250415303) (lf 135804250415303)) (lf 3211543)) (node (node (lf 1243022086335799314) (lf 1035913683047710748) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1531963) (lf 1103500669920936016) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 7674755355251759988778) (lf 122610245099727) (lf 122610245099727)) (lf 3178833)) (node (node (lf 2214846491) (lf 9150566939844758159404) (lf 2214846491) (lf 2214846491)) (node (lf 56630151012419) (lf 6789095454835348815892) (lf 56630151012419) (lf 56630151012419)) (lf 2040039) (lf 14228217940)) (node (node (lf 3288653861) (lf 9150566945342316298294) (lf 3288653861) (lf 3288653861)) (node (lf 6375989323) (lf 7453313350578433622038) (lf 6375989323) (lf 6375989323)) (lf 2023635) (lf 963882479772155980))) (node (node (node (lf 112710479126669) (lf 112163071557696) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405347) (lf 1026940568519573594) (lf 3691405347) (lf 3691405347)) (node (lf 5973401685) (lf 7453313358275015016484) (lf 5973401685) (lf 5973401685)) (lf 3326241)) (node (node (lf 118209782145171) (lf 8634031075386093895708) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356228129) (lf 8191020978444014092300) (lf 35738356228129) (lf 35738356228129)) (node (lf 1859683) (lf 909828284765159480) (lf 1859683) (lf 1859683)) (lf 3342687)) (node (node (lf 1318945) (lf 918839882200645684) (lf 1318945) (lf 1318945)) (node (lf 729169) (lf 7231862348601457147924) (lf 729169) (lf 729169)) (lf 1071985919098699946) (lf 963856091493089308)) (node (node (lf 102816082665643) (lf 963872581281824826) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465229) (lf 7674566195271317061658) (lf 5436465229) (lf 5436465229)) (lf 2040055) (lf 117657073090646)))) (node (node (node (node (lf 548899) (lf 94568469331996) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 1035933474257371200) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 6125057710773940551712) (lf 1744981) (lf 1744981)) (lf 2015470)) (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (node (lf 101717107957927) (lf 1103500665894404116) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 828753595062485030) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391797)) (node (node (lf 6862900449933387776138) (lf 9150404810258172526636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 7453205258689818394636) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 7674737355146901635140) (lf 15369789605) (lf 15369789605)) (lf 3482023)) (node (node (lf 11476983971) (lf 1117012562409111604) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920104460) (lf 7453313349478921994260) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1958119) (lf 112159514787892))) (node (node (node (lf 7158066364012550996100) (lf 125355869110316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 1026932871938179148) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 7305793446681575456800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293453)) (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 1103496269324222506) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853197) (lf 7969885243834116915238) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 121506572230805) (lf 9150503889449974857772) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276964839618) (lf 7453277316283856453644) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16040911047) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 8412634131997808754742) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132676) (lf 7453205264187376533526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974947) (lf 981886982677020730))) (node (node (node (lf 1155211) (lf 116560447045686) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 9150611997831264501844) (lf 11879702701) (lf 11879702701)) (node (lf 118211661586583) (lf 7231889378995314442276) (lf 118211661586583) (lf 118211661586583)) (lf 3326231)) (node (node (lf 85771907383428) (lf 819740900531290140) (lf 85771907383428) (lf 85771907383428)) (node (lf 1414162721943142426) (lf 5903624713299868942348) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 7453313364872084783152) (lf 14967070879) (lf 14967070879)) (lf 3424597)) (node (node (lf 2080595991) (lf 1116987273641721900) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 7674539170375017906196) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 61030076604459) (lf 1106016)) (node (node (lf 466983) (lf 1116992771199860790) (lf 466983) (lf 466983)) (node (lf 7449862223) (lf 7674728322658879438870) (lf 7449862223) (lf 7449862223)) (lf 1728691) (lf 1053954472319729740))) (node (node (node (lf 112711552966797) (lf 12885688384) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 9150612001129799385178) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 909817289648881700) (lf 8120901719) (lf 8120901719)) (lf 3408169)) (node (node (lf 963870385950048390) (lf 1026906483659112476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953518256) (lf 7453160222693544607756) (lf 12953518256) (lf 12953518256)) (node (lf 15504023779) (lf 7453376419664914595896) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 106113677910173) (lf 1026926274868150324) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 6494001592850987663380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726061) (lf 1116978478823964700)) (node (node (lf 129205167022243) (lf 7822338327135587500096) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448525) (lf 7453223280784909303834) (lf 14027448525) (lf 14027448525)) (lf 2023639) (lf 1035947770391609434)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 8634103152771341254720) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531270608053633044) (lf 7674584212968361459744) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 991329)) (node (node (lf 10805715085) (lf 125358956118106) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 1103478676735262756) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350219) (lf 7674674288259443916838) (lf 122610379350219) (lf 122610379350219)) (lf 3522869)) (node (node (lf 8043618172539877081226) (lf 8043618180232095678508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042021443) (lf 6272631652368769122316) (lf 55531042021443) (lf 55531042021443)) (lf 15369543845) (lf 3506547)) (node (node (lf 15235113123) (lf 136347495694388) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301387) (lf 7305793440084505690132) (lf 121510062301387) (lf 121510062301387)) (lf 16040943823) (lf 9328918580))) (node (node (node (lf 11074183301) (lf 13690830900) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 8486529206778466173004) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 7969885240535582031904) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 12013723795) (lf 8633850931400998748188) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 1103490773510832196) (lf 8120639541) (lf 8120639541)) (node (lf 14832738461) (lf 8781559997477323096102) (lf 14832738461) (lf 14832738461)) (lf 3195211)) (node (node (lf 121506840682637) (lf 8412670155297269645356) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172895966150788) (lf 7453313345080875483148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 1105972)) (node (node (lf 1368103) (lf 8412670160794827784246) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 7231862349700968775702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 811059) (lf 1116994971498381370))) (node (node (node (lf 1155085) (lf 136351656640566) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 9150566962934502342742) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 792723698531827748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277083)) (node (node (lf 954848892909928580) (lf 8043645193033766928412) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550750362) (lf 6493920523659648335884) (lf 12550750362) (lf 12550750362)) (node (lf 53332690018385) (lf 7674728336952530599984) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 6375596055) (lf 981884780365135924) (lf 6375596055) (lf 6375596055)) (node (lf 5436399685) (lf 7231844334202947633172) (lf 5436399685) (lf 5436399685)) (lf 131407411962059) (lf 15436144742)) (node (node (lf 1333096279248781348) (lf 7896071256936496496698) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 16040730831) (lf 7969903249436533407766) (lf 16040730831) (lf 16040730831)) (lf 2007253) (lf 116557293027412))) (node (node (node (lf 7527046286980976582794) (lf 136352327729216) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387139475112869908) (lf 1053967664244621408) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 8120967257) (lf 7969876235535350530084) (lf 8120967257) (lf 8120967257)) (lf 3195179)) (node (node (lf 50031738724379) (lf 819749693805723692) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 6272586616372495335436) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 8781541992974418231352) (lf 15772475619) (lf 15772475619)) (lf 3359079)) (node (node (lf 105563922088092) (lf 112156629106740) (lf 105563922088092) (lf 105563922088092)) (node (lf 129207314784459) (lf 7453232284685629177876) (lf 129207314784459) (lf 129207314784459)) (lf 15906676941) (lf 954857688331354156)) (node (node (lf 8633913990596238000266) (lf 9150503900445091135552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5839167571) (lf 8191102050933888303130) (lf 5839167571) (lf 5839167571)) (lf 16577650871) (lf 125353386082400)))) (node (node (node (node (lf 1335431) (lf 128653330300956) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 9150639008433912496192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530389) (lf 7453250305681208459296) (lf 119311307530389) (lf 119311307530389)) (lf 3227907)) (node (node (lf 14027071633) (lf 15435874400) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675685277846) (lf 1103492970386636836) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610245066907) (lf 891803990382592038) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 15944730714125) (lf 7822284272944942678060) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 7231871351402665394188) (lf 55531042086981) (lf 55531042086981)) (lf 13208400242012121219142) (lf 3408249)) (node (node (lf 3557138469) (lf 7527136373262611120182) (lf 3557138469) (lf 3557138469)) (node (lf 121509793849485) (lf 7674755343157132083220) (lf 121509793849485) (lf 121509793849485)) (lf 1958097) (lf 136347495333899))) (node (node (node (lf 1237127) (lf 786484) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 9150548947436481200212) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 6789149506826970382372) (lf 119311441748167) (lf 119311441748167)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 954848888547082268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 1103512763743715396) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034767) (lf 7453313361573549899818) (lf 53332690034767) (lf 53332690034767)) (lf 3440973)) (node (node (lf 990879889489084556) (lf 963864884700430380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5839052867) (lf 5682272796012252938260) (lf 5839052867) (lf 5839052867)) (lf 135805189808295) (lf 12483387450)) (node (node (lf 1035923583015338118) (lf 8412679167994082541622) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465223) (lf 7453232285785140805654) (lf 5436465223) (lf 5436465223)) (lf 2007267) (lf 1026926277485690944))) (node (node (node (lf 1207006484530044938) (lf 125356808634426) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 3691421747) (lf 1117010363385905238) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 7674638258362913259556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178785)) (node (node (lf 1252030385236402194) (lf 7896161312436369653788) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11732417495893667069982) (lf 7305577262904345001996) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338081) (lf 7969885249331675054128) (lf 6510338081) (lf 6510338081)) (lf 3473755)) (node (node (lf 14966595743) (lf 864793387331960884) (lf 14966595743) (lf 14966595743)) (node (lf 729159) (lf 7969714097152671875092) (lf 729159) (lf 729159)) (lf 1071986469458690250) (lf 16644137080)) (node (node (lf 58827831877675) (lf 918836585008037946) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972615) (lf 6789122479731647971354) (lf 14966972615) (lf 14966972615)) (lf 8121147447) (lf 1053958870366240852))) (node (node (node (lf 1187975) (lf 117661971955796) (lf 1187975) (lf 1187975)) (node (lf 34638441930791) (lf 1117021358502264928) (lf 34638441930791) (lf 34638441930791)) (node (lf 136354006221012) (lf 7969930278730879074340) (lf 136354006221012) (lf 136354006221012)) (lf 3326251)) (node (node (lf 85232590957989897410068490) (lf 954857684640104492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6644359235) (lf 7453178237092054122508) (lf 6644359235) (lf 6644359235)) (node (lf 8634112179769926238370) (lf 8781650079365475319864) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359083)) (node (node (lf 1335331) (lf 116554675683380) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 7231889370199221420052) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 61030076833839) (lf 94564442800139)) (node (node (lf 26941055131661) (lf 9150539929242110165056) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 7453277323980437848090) (lf 14430150867) (lf 14430150867)) (lf 16711884985) (lf 128652189450336))))) (node (node (node (node (node (lf 548875) (lf 1117019160754192486) (lf 548875) (lf 548875)) (node (lf 1351106279510409228) (lf 8486484164185122619456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134467) (lf 7674728324857902694426) (lf 14430134467) (lf 14430134467)) (lf 16376496348)) (node (node (lf 1433739) (lf 136353669906516) (lf 1433739) (lf 1433739)) (node (lf 65425170161703) (lf 1103496267310956556) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 7305703377987562766374) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 120409073885339) (lf 7084369473998944649260) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 6789122472035066576908) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 936857579513495614) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 11476967587) (lf 1117010363385823284) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7674638249566820237332) (lf 42336231399437) (lf 42336231399437)) (lf 16040943847) (lf 1116987274916986924))) (node (node (node (lf 1335443) (lf 117659287601196) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 9150548943038434689100) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 7453313356075991760928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149)) (node (node (lf 1812111379) (lf 136354743648356) (lf 1812111379) (lf 1812111379)) (node (lf 3825655861) (lf 1103492970520854566) (lf 3825655861) (lf 3825655861)) (node (lf 990912328639266970) (lf 7969876236634862157862) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 88521223397517) (lf 918828888426643500) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 7453250294686092181516) (lf 117111747289221) (lf 117111747289221)) (lf 15504007367) (lf 3539321)) (node (node (lf 125905692565637) (lf 8486367065097252634678) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 6272586621870053474326) (lf 130306155323533) (lf 130306155323533)) (lf 15906513073) (lf 1116992772475125814))) (node (node (node (lf 221195) (lf 102266795671606) (lf 221195) (lf 221195)) (node (lf 4362477613) (lf 1053958868151566420) (lf 4362477613) (lf 4362477613)) (node (lf 119311441649815) (lf 7674593222366639472676) (lf 119311441649815) (lf 119311441649815)) (lf 3227927)) (node (node (lf 1243039678521843730) (lf 7084369465202851627036) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 34638576050203) (lf 1103512764549021776) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070935) (lf 7969903260431649685546) (lf 14967070935) (lf 14967070935)) (lf 3342673)) (node (node (lf 2214846487) (lf 1026915279752134700) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511682) (lf 7231817312605183361044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2040037) (lf 14362402902)) (node (node (lf 319525) (lf 1026920777310273590) (lf 319525) (lf 319525)) (node (lf 7449731147) (lf 8781478923887937257494) (lf 7449731147) (lf 7449731147)) (lf 2023603) (lf 112159514951756))) (node (node (node (lf 112711552868493) (lf 116561118134336) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856883) (lf 1035947767908532314) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 7674674287159932289060) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 118209782210711) (lf 8043744272225569259548) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356162593) (lf 8781316788803793485836) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7305793459875714990136) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 53330676293661) (lf 954868679756480564) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061658427460) (lf 7453223277486374420500) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 1941739) (lf 981870490002604060)) (node (node (lf 129204361732267) (lf 981886979791339578) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510223439) (lf 7969714100451206758426) (lf 6510223439) (lf 6510223439)) (lf 16712130775) (lf 119855827910746)))) (node (node (node (node (lf 1161964990027153418) (lf 100066027552796) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 95119232770189) (lf 1053947873035288640) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369477) (lf 6789140497428692369440) (lf 48933972369477) (lf 48933972369477)) (lf 2015454)) (node (node (lf 1695903) (lf 128657222615126) (lf 1695903) (lf 1695903)) (node (lf 101717107957911) (lf 1103492969715548186) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 7231952430489609371686) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424565)) (node (node (lf 8043492070650799079562) (lf 7084387488397454164012) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 7674566187574735667212) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 7969885260326791331908) (lf 125909316706469) (lf 125909316706469)) (lf 3359091)) (node (node (lf 12013854883) (lf 125351037239348) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 7674674278363839266836) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1958095) (lf 117653515960331))) (node (node (node (lf 10000375941) (lf 136350985551916) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 1035940071327137868) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 7674728328156437577760) (lf 1761367) (lf 1761367)) (lf 3162383)) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 1103490772705525816) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 7674755353052736733222) (lf 14832853149) (lf 14832853149)) (lf 3260743)) (node (node (lf 121506572230797) (lf 7896161321232462676012) (lf 121506572230797) (lf 121506572230797)) (node (lf 954875284410613892) (lf 7969786150348663422988) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040911015) (lf 3383707)) (node (node (lf 125355399856260) (lf 9150503894947532996662) (lf 125355399856260) (lf 125355399856260)) (node (lf 8117504253868195217548) (lf 6125057705276382412822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974931) (lf 102263910301754))) (node (node (node (lf 1269899) (lf 117659958689846) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 9150621005030519259220) (lf 12953460911) (lf 12953460911)) (node (lf 135804653068487) (lf 7453250307880231714852) (lf 135804653068487) (lf 135804653068487)) (lf 3162395)) (node (node (lf 954848892909928580) (lf 8486322014807327686684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 6051198665889813790732) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967038159) (lf 7969822198936891752496) (lf 14967038159) (lf 14967038159)) (lf 3473749)) (node (node (lf 4228112411) (lf 8634112148975479734316) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575395639430) (lf 7969687075554907602964) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1630363545429098570) (lf 1138784)) (node (node (lf 401445) (lf 8486529194683838267446) (lf 401445) (lf 401445)) (node (lf 14027448523) (lf 7453376400973216923670) (lf 14027448523) (lf 14027448523)) (lf 1108019663920054450) (lf 1117004866834595916))) (node (node (node (lf 6346382602072256233604) (lf 125357211287616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 9150621008329054142554) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 7305793448880598712356) (lf 6510288981) (lf 6510288981)) (lf 3457321)) (node (node (lf 963870386419851398) (lf 1035913683048071196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953518240) (lf 7674521151578461880332) (lf 12953518240) (lf 12953518240)) (node (lf 15772459235) (lf 7674737348549831868472) (lf 15772459235) (lf 15772459235)) (lf 3457381)) (node (node (lf 106113677893777) (lf 1035933474257109044) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 6789149498030877360148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941733) (lf 94567328546860)) (node (node (lf 6862972516324592599178) (lf 918839883542921280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432081) (lf 6789149501329412243482) (lf 14027432081) (lf 14027432081)) (lf 2023607) (lf 1053962168901124186)))) (node (node (node (node (lf 1335429) (lf 10469769244) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 9150611986836148224064) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 6789149504627947126816) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 991297)) (node (node (lf 11879456909) (lf 126458467762266) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 1103483074781839396) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 7969822193439333613606) (lf 122610379350171) (lf 122610379350171)) (lf 3359031)) (node (node (lf 1286173) (lf 837764095133827116) (lf 1286173) (lf 1286173)) (node (lf 5704884293) (lf 7453223273088327909388) (lf 5704884293) (lf 5704884293)) (lf 9003074083391570215076) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 1117018059967332404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 7453367392674450538516) (lf 114912724082829) (lf 114912724082829)) (lf 16040911023) (lf 125353654517812))) (node (node (node (lf 13221666949) (lf 14227767348) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 9150611993433217990732) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 7969930276531855818784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293455)) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 1103492972534120516) (lf 8120705081) (lf 8120705081)) (node (lf 995415378645057692) (lf 7969930279830390702118) (lf 995415378645057692) (lf 995415378645057692)) (lf 3293515)) (node (node (lf 121506572181645) (lf 8486457131592242069548) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026937276964839556) (lf 7674674273965792755724) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407143526599) (lf 1138740)) (node (node (lf 6912663591) (lf 8486457137089800208438) (lf 6912663591) (lf 6912663591)) (node (lf 8707854109071898083468) (lf 7453223278585886048278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 679987) (lf 981890281211904064))) (node (node (node (lf 42334217805837) (lf 105565599039546) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460881) (lf 1026938369496318038) (lf 12953460881) (lf 12953460881)) (node (lf 8191327264458147414166) (lf 7231916400593078714404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293467)) (node (node (lf 116558702747780) (lf 864776896805077020) (lf 116558702747780) (lf 116558702747780)) (node (lf 102816283967642) (lf 6789068428839538032652) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018337) (lf 7969876242132420296752) (lf 53332690018337) (lf 53332690018337)) (lf 3424599)) (node (node (lf 6375858207) (lf 100062001020980) (lf 6375858207) (lf 6375858207)) (node (lf 5973270597) (lf 7305631310497920057364) (lf 5973270597) (lf 5973270597)) (lf 131407411962027) (lf 15436177510)) (node (node (lf 1400875) (lf 8412580091001303466042) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 6051252716781923729434) (lf 13893198023) (lf 13893198023)) (lf 2023543) (lf 116557561462868))) (node (node (node (lf 7527046286980775231620) (lf 13690994764) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387137825643986964) (lf 1117018059967332448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762043093) (lf 7674737337554715590692) (lf 136903762043093) (lf 136903762043093)) (lf 3244331)) (node (node (lf 85231410240267290920763402) (lf 837764092583641132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 6789095450437302304780) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 7674755362948341383224) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 864779649745649808) (lf 1026932871938015284) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8043708269824413548682) (lf 7674593213570546450452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906676909) (lf 963864887586111532)) (node (node (lf 8633913991695749628042) (lf 8043735284817523802176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107603027) (lf 6789167515727921758234) (lf 6107603027) (lf 6107603027)) (lf 2039929) (lf 125353654517856)))) (node (node (node (node (lf 1597575) (lf 136349911810076) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 954875277631717452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 7674611234566125731872) (lf 121510599237829) (lf 121510599237829)) (lf 3260675)) (node (node (lf 14027202705) (lf 15704342624) (lf 14027202705) (lf 14027202705)) (node (lf 1107986675685179542) (lf 1103496268921569316) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245001371) (lf 909818389160509478) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 18143888187405) (lf 864785692898099244) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 7453232280287582666764) (lf 117111747289283) (lf 117111747289283)) (lf 13208400242012121219110) (lf 3424633)) (node (node (lf 6778363941) (lf 7822284278442500816950) (lf 6778363941) (lf 6778363941)) (node (lf 130305886871693) (lf 8781559987581718446100) (lf 130305886871693) (lf 130305886871693)) (lf 1958065) (lf 136348770959412))) (node (node (node (lf 1368199) (lf 15301640244) (lf 1368199) (lf 1368199)) (node (lf 16040452267) (lf 981901273442500692) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 747687702258040868) (lf 119311441748119) (lf 119311441748119)) (lf 3227925)) (node (node (lf 1220629) (lf 963856087936040988) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 1103496271203270726) (lf 16644513974) (lf 16644513974)) (node (lf 105784551419033653416149022) (lf 909820588183765034) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457357)) (node (node (lf 990878240020267148) (lf 8412679162496524402732) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6912794691) (lf 7453160227091591118868) (lf 6912794691) (lf 6912794691)) (lf 9076870067985174806694) (lf 12886007872)) (node (node (lf 1035927981061849222) (lf 8486466144289054965814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6376005711) (lf 7453250300183650320406) (lf 6376005711) (lf 6376005711)) (lf 2007251) (lf 1053947875249963072))) (node (node (node (lf 95117487743109) (lf 126456320278586) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959857203) (lf 8486529212276024311894) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 7969786163542802956324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211553)) (node (node (lf 1252047977422446610) (lf 8043735265026314502172) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11732412989545260630046) (lf 7453151215494289850380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510288977) (lf 7674755358550294872112) (lf 6510288977) (lf 6510288977)) (lf 3490139)) (node (node (lf 10671579287) (lf 918836583665713204) (lf 10671579287) (lf 10671579287)) (node (lf 5973352517) (lf 6125057704176870785044) (lf 5973352517) (lf 5973352517)) (lf 1071986469458690218) (lf 774704907143184412)) (node (node (lf 90068884478223274941366282) (lf 8633995063081749282874) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 7231844337501482516506) (lf 16040714439) (lf 16040714439)) (lf 7986798679) (lf 1117009264881107028))) (node (node (node (lf 1302673) (lf 14227865684) (lf 1302673) (lf 1302673)) (node (lf 34638441930775) (lf 9150621013826612281444) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354006221012) (lf 6494019617145101828134) (lf 136354006221012) (lf 136354006221012)) (lf 3375405)) (node (node (lf 87421711769747) (lf 963864884029063212) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 7674539165976971395084) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 891820483057057854) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 2617548835) (lf 1026937269984591924) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 7453250299084138692628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13503516619794991923246) (lf 94567328907308)) (node (node (lf 24741897609229) (lf 963875879816708160) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 7453313352777456877594) (lf 14698586323) (lf 14698586323)) (lf 1121531563521802424) (lf 136348770959456))))) (node (node (node (node (node (lf 286739) (lf 1117021359509012586) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 9150566950839874437184) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 7453376403172240179226) (lf 14430134419) (lf 14430134419)) (lf 16577847519)) (node (node (lf 1695883) (lf 14362083414) (lf 1695883) (lf 1695883)) (node (lf 93696104730989123407855654) (lf 1103472078591655956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 7453277330577507614758) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 120409073901723) (lf 7527091331768779194412) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 7231844329804901122060) (lf 14161600707) (lf 14161600707)) (node (lf 195719848296484) (lf 936859778536783934) (lf 195719848296484) (lf 195719848296484)) (lf 3309935)) (node (node (lf 12013838499) (lf 119853210615860) (lf 12013838499) (lf 12013838499)) (node (lf 44535388872717) (lf 7969786154746709934100) (lf 44535388872717) (lf 44535388872717)) (lf 1958123) (lf 102263909990452))) (node (node (node (lf 1597587) (lf 119858310889516) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 981896875395989580) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 7674674284960909033504) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136309) (lf 1103489672254357546) (lf 66524279136309) (lf 66524279136309)) (node (lf 999919527894007962) (lf 7453376409769309945894) (lf 999919527894007962) (lf 999919527894007962)) (lf 3350935)) (node (node (lf 121506840682651) (lf 8412634126500250615852) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907840311429) (lf 7674611223571009454092) (lf 125907840311429) (lf 125907840311429)) (lf 15504007335) (lf 3187075)) (node (node (lf 94569074278532) (lf 9150449851752004452406) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793800333) (lf 7453178242589612261398) (lf 121509793800333) (lf 121509793800333)) (lf 1712305) (lf 864793392365174842))) (node (node (node (lf 352267) (lf 105565330604086) (lf 352267) (lf 352267)) (node (lf 1369129474381430828) (lf 1117009263874277460) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 7969741127546529169444) (lf 122609976631495) (lf 122609976631495)) (lf 3277079)) (node (node (lf 117108525670547) (lf 7527091322972686172188) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 5534689831825006821388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099679) (lf 8191264189316566958122) (lf 122610245099679) (lf 122610245099679)) (lf 3375445)) (node (node (lf 4228128799) (lf 1035922479141093420) (lf 4228128799) (lf 4228128799)) (node (lf 118211393151171) (lf 7305604288900155785236) (lf 118211393151171) (lf 118211393151171)) (lf 16644882660) (lf 14362435670)) (node (node (lf 3825606695) (lf 1035927976699232310) (lf 3825606695) (lf 3825606695)) (node (lf 6375989319) (lf 7305793441184017317910) (lf 6375989319) (lf 6375989319)) (lf 1859795) (lf 1026932874555457612))) (node (node (node (lf 95118293049477) (lf 117660629778496) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 1053962166686449754) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 7969822192339821985828) (lf 6510288983) (lf 6510288983)) (lf 3260711)) (node (node (lf 819742003734659206) (lf 963856088607408156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592289) (lf 5682272791614206427148) (lf 4362592289) (lf 4362592289)) (node (lf 7181475939) (lf 7453367412465659838520) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 1297071879269629980) (lf 981890277923356724) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1663051) (lf 7674584206371291693076) (lf 1663051) (lf 1663051)) (lf 15906726117) (lf 85771235885084)) (node (node (lf 102815948431523) (lf 1026922976333529146) (lf 102815948431523) (lf 102815948431523)) (node (lf 6510223437) (lf 6272631660065350516762) (lf 6510223437) (lf 6510223437)) (lf 16712130743) (lf 119856096346202)))) (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 1116998268757999680) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 738678303980027936) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 1949918)) (node (node (lf 1695919) (lf 136353804124246) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 1103473179177041956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 7305739406784581795878) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473717)) (node (node (lf 8043618172539944263818) (lf 7527109346167288709164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8338874188302428700867) (lf 7969714092754625363980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676933) (lf 7969930296323065118788) (lf 15906676933) (lf 15906676933)) (lf 3391859)) (node (node (lf 15235080355) (lf 126450683084852) (lf 15235080355) (lf 15235080355)) (node (lf 1495239061920055308) (lf 7969822183543728963604) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1958063) (lf 119856096297012))) (node (node (node (lf 11074117765) (lf 12214255668) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 1053954470105055308) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 7969876233336327274528) (lf 48934106488855) (lf 48934106488855)) (lf 3211535)) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 4362543157) (lf 1103496270263746616) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 7969903258232626429990) (lf 14832804045) (lf 14832804045)) (lf 3342663)) (node (node (lf 88521223348365) (lf 8043735273822407524396) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 7231952416195958210572) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577781959) (lf 10470121500)) (node (node (lf 1026915284114751620) (lf 7896161326730020814902) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707800064226900869260) (lf 6272631657866327261206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899) (lf 1026922978950807610))) (node (node (node (lf 1400971) (lf 119858981978166) (lf 1400971) (lf 1400971)) (node (lf 106114751766673) (lf 9150639019429028773972) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 7969759141945038684196) (lf 122609976533143) (lf 122609976533143)) (lf 3195163)) (node (node (lf 116558702747794) (lf 9150404801462079504412) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550815914) (lf 6124985642184786214924) (lf 12550815914) (lf 12550815914)) (node (lf 14967038111) (lf 909823886718648368) (lf 14967038111) (lf 14967038111)) (lf 3490133)) (node (node (lf 6375596059) (lf 9150638997438796218412) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575865442438) (lf 6272613642368306118676) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1630363545429098538) (lf 15301927012)) (node (node (lf 466981) (lf 9150611981338590085174) (lf 466981) (lf 466981)) (node (lf 14027448519) (lf 7674737329858134196246) (lf 14027448519) (lf 14027448519)) (lf 2040053) (lf 1117004867103031372))) (node (node (node (lf 7526974222789667537028) (lf 126456722931776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837769598262853778) (lf 9150639022727563657306) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769429) (lf 7453367401470543560740) (lf 66526963769429) (lf 66526963769429)) (lf 3522857)) (node (node (lf 7896026205551422750854) (lf 1053928081825988636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953452704) (lf 6051225687487578062860) (lf 12953452704) (lf 12953452704)) (node (lf 15369789635) (lf 7969885253729721565240) (lf 15369789635) (lf 15369789635)) (lf 3506533)) (node (node (lf 864779649745649808) (lf 1116998268757737524) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291233317385788735498) (lf 7231871355800711905300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1941709) (lf 837764098019508268)) (node (node (lf 8633859947400709554314) (lf 8412634137495366893632) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912791199888) (lf 7453232287984164061210) (lf 114912791199888) (lf 114912791199888)) (lf 16577781975) (lf 1117012563415990362)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 8634112159970596012096) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237843) (lf 7453232291282698944544) (lf 121510599237843) (lf 121510599237843)) (lf 794689)) (node (node (lf 14026940557) (lf 136354072559706) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 1103489671851704356) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733373595) (lf 8191183122324250886182) (lf 121510733373595) (lf 121510733373595)) (lf 3359035)) (node (node (lf 18143888236565) (lf 8633913990591875072044) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778626117) (lf 7969732107153134878732) (lf 6778626117) (lf 6778626117)) (lf 1892455) (lf 3252619)) (node (node (lf 1351717) (lf 1117021358502264884) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 7674728321559367811092) (lf 121509793849541) (lf 121509793849541)) (lf 1958125) (lf 128652189450292))) (node (node (node (lf 13221798021) (lf 14362001460) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 963886874932985940) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 6272640672762163413028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326223)) (node (node (lf 12013756563) (lf 864776894657495068) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 1103496271069052996) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 7453277332776530870314) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 720662262378037388) (lf 8634031084182186917932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 909804095509348364) (lf 1630279) (lf 1630279)) (lf 127008828350631) (lf 12214919222)) (node (node (lf 10847144912193109418018) (lf 9150539923744552026166) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1695823) (lf 6494001593950499291158) (lf 1695823) (lf 1695823)) (lf 1666396739890462770) (lf 105559559241739))) (node (node (node (lf 1206988891270258698) (lf 117660227125306) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 864788446912544912) (lf 1035945568885276758) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9076798002144061571222) (lf 7305703376888051138596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440925)) (node (node (lf 1237015) (lf 8412580074508629049372) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 666609714825691148) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338129) (lf 7453376415266868084784) (lf 6510338129) (lf 6510338129)) (lf 3359067)) (node (node (lf 10805829787) (lf 1035927976698888244) (lf 10805829787) (lf 10805829787)) (node (lf 581701) (lf 7453205263087864905748) (lf 581701) (lf 581701)) (lf 131407411765419) (lf 15704612970)) (node (node (lf 32438747504683) (lf 8486367067296275890234) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972619) (lf 6125039693076896153626) (lf 14966972619) (lf 14966972619)) (lf 8121147495) (lf 1026937272601968724))) (node (node (node (lf 1216014783430770698) (lf 126457528238156) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 1387139475112755220) (lf 1053968763756265568) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136354006221012) (lf 7969885242734605287460) (lf 136354006221012) (lf 136354006221012)) (lf 3260715)) (node (node (lf 85232590831888008332066826) (lf 864785690750517292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033746499) (lf 7231817308207136849932) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 8781560007372927746104) (lf 15772442819) (lf 15772442819)) (lf 3424615)) (node (node (lf 105563922088080) (lf 1035940071326974004) (lf 105563922088080) (lf 105563922088080)) (node (lf 8634004080183119200394) (lf 7969741118750436147220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906480301) (lf 981879286095626284)) (node (node (lf 1417261) (lf 954868680561950784) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 7453250302382673575962) (lf 5704933395) (lf 5704933395)) (lf 1693419988264353848) (lf 126452897726560)))) (node (node (node (node (lf 1204363) (lf 11543150636) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 9150539935839179931724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 7453277327278972731424) (lf 119311307415701) (lf 119311307415701)) (lf 3318163)) (node (node (lf 936845490254913676) (lf 16643981408) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1107986125593821334) (lf 1103478676869480486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 999920078253867210) (lf 7305793449980110340134) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211583)) (node (node (lf 1279038238836817932) (lf 8412580083304722071596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 7969741114352389636108) (lf 125907840311491) (lf 125907840311491)) (lf 13208400238163494748198) (lf 3449251)) (node (node (lf 6778429477) (lf 8043645207327418089526) (lf 6778429477) (lf 6778429477)) (node (lf 121510062301381) (lf 5903651740395191353366) (lf 121510062301381) (lf 121510062301381)) (lf 16040730801) (lf 100064618610742))) (node (node (node (lf 1630343) (lf 15435874356) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 9150566961834990714964) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 7231871364596804927524) (lf 122610110881991) (lf 122610110881991)) (lf 3277077)) (node (node (lf 29139004465171) (lf 981870486713958428) (lf 29139004465171) (lf 29139004465171)) (node (lf 136352328261814) (lf 1103500669249847366) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393488019486) (lf 7453367404769078444074) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3490125)) (node (node (lf 990879889489035404) (lf 981879283209945132) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5839118407) (lf 6125012668180596998164) (lf 5839118407) (lf 5839118407)) (lf 1892581) (lf 13691347020)) (node (node (lf 1035927981531652230) (lf 9150548930943806783542) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449747535) (lf 7453277321781414592534) (lf 7449747535) (lf 7449747535)) (lf 2007219) (lf 1116998270033264704))) (node (node (node (lf 112709673787525) (lf 128655343566906) (lf 112709673787525) (lf 112709673787525)) (node (lf 3557187603) (lf 9150611998930776129622) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 7231952429390097743908) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 1252047979033116695) (lf 954848889352650780) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1581121) (lf 7674512144379207122956) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 8191264192615101841456) (lf 53332287299617) (lf 53332287299617)) (lf 3277151)) (node (node (lf 14966579355) (lf 981886979388424244) (lf 14966579355) (lf 14966579355)) (node (lf 663621) (lf 6272631656766815633428) (lf 663621) (lf 663621)) (lf 1071986469458493610) (lf 918820095219302428)) (node (node (lf 90068884532267570048622602) (lf 7896161328929044070458) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 7305631313796454940698) (lf 16040845519) (lf 16040845519)) (lf 7986798647) (lf 1117009265149542484))) (node (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (node (lf 31339772698647) (lf 9150639028225121796196) (lf 31339772698647) (lf 31339772698647)) (node (lf 16644776150) (lf 6789167522324991524902) (lf 16644776150) (lf 16644776150)) (lf 3391789)) (node (node (lf 102815008792731) (lf 981879282806980652) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624713411) (lf 7969687071156861091852) (lf 13624713411) (lf 13624713411)) (node (lf 195719848542276) (lf 909834881834975294) (lf 195719848542276) (lf 195719848542276)) (lf 3441003)) (node (node (lf 2885984291) (lf 1117009263874179124) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 7674611227969055965204) (lf 1679437) (lf 1679437)) (lf 1648378493627121710) (lf 1026915282369413164)) (node (node (lf 26941055082509) (lf 8486466149786613104704) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 8191183115727181119514) (lf 14295916739) (lf 14295916739)) (lf 2007277) (lf 1035953267949748324))))))
set_option maxRecDepth 524288 in
private def p25137 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb140a68aa50126011c112804b039a310c7158115026603d432987050cee077c0fb8071035638b62b986049c57024c0b84e07807605640734de3808a028405480f502362e0a585cb0b0232045c56e4b0b9616046c5ab4ddb808e05341628e3901e936ee02386610cba1c1439486770c9e381a5dfcddb03bd1b0e0a682831bc5091e1238e328c8f00a401381af1abe034a1a1c6c307d1091e1238343190e32045f78bbb044a011c162814d014e191c07a8bbf182e0b9408b8b731b7619cc3948df58d3e0b626ddc02d008e08940f081df02f605fc0fb81a718852efe08a822501262efc3504cd79a6232c25dfc6730e521a7c5df46a1808e012c0f081df02fe07dc6dd8c428c8f0b1402382250ca61c1433b81e103be05ec0bf81f7188600bc0d34645829a0b1402382251bc6191c32287050e2e19dc35081df048a37d2343c6a505b90d0e71a83428ccb011408a812f01ea029459e43439c5608bc022814d1c7a072465b42479c660d0c71a8c8719022fbc58e8225008e0b140fd81df0ce619e439486e10d0e18ac02b81150232305c3328225048d2efe11282d90ccb0b7c0b943439c5a38cc022814d0686321c6408b1d044a0b140fd8e3b03bd0d0e0a68045045e072465b8bbf058a060405381e10cea19cc38b87290c361914332862f001a03840db807705e60d0c2168517076e335c1a8c03f06a138f6162818103c238ee33987290d3e0b7271ccddd03c138de2c3860e9bbb37743294e35850607245df46a58dc21a92719cc9d0392333a718c5c30c1938be7178bbb04fa3242717c28304f62f0a716cbef1c5707245fd46b78d4e1ada326c7270c9938a6026815f1c3d389e0c18e25847e386e01e8e1a9b87370c0f04d25809e3492489c3d10b5118ce3198076921f244c1b4890e9c47045407a4e21813a0f3c0484e1f813a38761e880909bfb36d402d463f8e0a18fa318c0770c621c5c3228dfd01b5386e29681ba9c0300f47004e198a36385e38786f49bff0bdc6ff4e1585d205da359c7290d65384e027823501210de602883789c23094c0484e0f813205c2706c2e902dd382e079872e9b5701dc6d580dc86fb01441be4e09807a08dc0484e0783c2001c07a4e058a3218d603b86351c071b8438385809c0314cc1a746378c6e01da6ffc54b06dd37f613c81b88c5b18b403b470f8e561c3c2db4dfb830a087a6fcc033019537de12882ee9beb0b1416b46a38e0a1a8a328cdad0ca1367e00680771b3e18626f9c6e10cf137c601d8161088203a26f6c14d008a37b26f7c18504351abe35386ae9bdb0b5c07a86a50dc219526c6cd8d1b9136d66da80769bd706140d34de98c5e01da6d0c2c500ee368407a4de7812a095a6f2c5f50579378e05380da9bc30fe425c848a9bbf05140b380db1b5a197a6eec7050ced376e02b8dd98cf21b843154dd7812a083c12b4dd5809602541078dba9ba7220c060881a9ba308dc0dc4dcf8d1e19b6385866c8e3b1c7c38e4dcd8c6a01da364c72b0d91372e12e82729b9309741384dc787a602426dec25d1b7937160ee8dc380ee367c33946718e4e19c26e0c7170cc936fe03b8dab01c136f61388d8305911a5e39686968c4b1ca43124d3f8b6e34fc3734dbb805e01b26dcc7290ce536de03b80591b6b18b439386229b6718c403b46ab8e2e1aaa6d8c051079a02426d7cdab00ed36a66d480769b5b1c5c3224dab8c8a1c5c3184da98c66352c06d46418e4e19026d3c7050ca536960a580da9b471ca43274da18c9e367e394862e9b3b196c0b44d9982ce01dc6cc865a821f01340874d9b8152039a333c6470e0a199a31dc7290c7534fe396870c8cd3014469f461f8c3e19a237ec72b0df906c633480770c3e18d20d4c1a9002a06c26ccc7270c59365e00b8029034d36560e3851c822701340894d938b16182a6c1cd830d2d36462e984750bf9363e0c6818f0b99363638d868b8e561a2a6c5c5dd068210d26c4c5e70b9e0adc2fe4d879a8600aa6c2c02f03551a5639686949b071cb43444d8187ea1042388c7110b6d35fe1f685a88d971c7c3654d7d8bc6182a36ec5e30b1a182a36bc59d05d5188631086d709111a7624582c90dba1b9434e4d7b8d8e35e639686d69aef16e43024d75891635ce2db86d90e3e1c42369c72d0da535c616882d304d607ba6b7cd650b991a3638f868c9adb0bbc6b5c255049a02426b4c5970c09359e2ce82ee9acb009401384fa9ac7064c11e81ee9ac308ec0f74d5f895e15cc19183aa9abb118c6adc3f3081d356622784470175355e17581729aab02b4065445b860a116a6a9c05107aa0c141be4d518152032a6a7c081011a05c26a6c03f069617bc1a44d4b8e0a191a6a4c34b0a4b149429785cc9a8f17ac69b4d45810e02240154d43830e06242e64d41807e0f541a44d3f87ae0df269ec5fb090134ee2e085c708ad34e61e88d3782b613420bcc15902e105ce0bc807d02e534d62e785e30bf934ce045817488b701441ea837488ab116c2e184549a63056c0b84d2b80a20bfc6954d2f879e34b601f82fd069534ae1c883cd06e934a61e783489a4f12cc3024d25847a07c2691c18b03d91ba639586e89a430da42474d1f8172043268ec3ff080200aa68dc18b0476070268cc4b907f212221b2c46707ce0d9268bc46b08e627f268ac46b08e626e2689c1b50552074a1b2c34106c9) (q (ReplayFast.packedGroup 6 0xcc03b8119182e320464e82c5045632cc169869f1b7207840ef817b03ee01540d5856d0a26169c2ce855f075e27720b7c099193a022c6588cb302dd32c664e814d058a08ac022869f0d46368c6dc863303c232c4003848301f5351e0bf81fd03c236e46f98de90c56016c1f18e4099670b7c1748d1f04f2366c7174cb1876e08e465983cb1962351c3054cd79baa00bc71d470b97de320466b8c17193a08ac6e282c51c560b7c0a18dbb02d201dc04a80450e162dcc0168e471886217e1078dd700e208e4169856f10bd391e0bf81e11b7237a41f28e4099af371403b8c8117de335c0978b730e1632726e2c077012a2fbc0228c81022a3754621817f19ae305c0a1811716e600b403681f70b3a169c6598cad045a0efc6e2485f8abe217a66bc07719022fbc64e8dd5188605fc022822b058a05340f08db9012a37a42d38cad077a335a719c2c5045619343388e45000e0782385c0a50e1605ec0bf8c43005e38ca722c2c5029a03d2721c26505a939062d38cac9c7f095c71ec571043938ee10780711c7315bc6934e2b828638aa71ac56f0c0938ce10781a69c43145c1a54e0181d2009c1a44dff82d20164312865c9bfb0c041984df589da15826f6c2fd087e378e1ed83488e5b07f43964ddd8a161732393c63d1b5a1c9a6edc25d058d376630b81669ba312bc212400d9a9600326d2c3cf07dd36762d086049b2315140d44d6380520cba23ec5fb08f935862e786049aaf10cc0704d558c5a3672328c0dd0ca203da6a8c42d09a118fe31f800c9a9304540b94d41804a004c0d34d29895e1812691c09302ed333e30e8688868718b41a14bcd8bd618225e4cbc917a234bc5e64caf87461812653c36306b232bc653841f190f144c5fdc2fd06612eee1f281688e5b05fc395c0571bb20772394c56b04351c9e062846301b91c7e04d817086030c0c18085cc842b00bc10a83a900e11c5e1d486048e2b085430246a1806619cc6a8829e853b046c14e4687815200cc065865581a212c409d464781360fba322c0a91bf101de32280770caa09e46678bfb029a32dc162822b0302191a32ac1c90c89191e71d81e0853b02943854297852e171414e464580ee09e45f78c9d1902321c162822b029a191458e81fb1c76077a322cbef193a0534640822b058a321c03b8279009619145dd803b0caa305c17282d70e2a1a7c5b98db9005a02a40f081df02f6001c0bf81f7005637b462181150d4201d404b86468cab2fbc3228bbb02b2053416286870caa04bc5b9465597de0b140a686451776056432a8687812608ac0b786a105be19dc35182d68cab2fbc052814d04560b1408a80f50d0e1952318c03d0c611c560a18e348c8f005c3234713808637f2388c03f1a911c2e1158dda8e1301246ff47078966355a382c03f1c411bde01981a681eb011407a405b8086016a0eec04703b903de02280f681f7011407d40578086015a1b6c04906d90dae024836a80b3010c02c41e1808e07821b7c04906dd077e02381de8dd71c7c38846e58e3e1bda36ac71f0da91ae638f86ea8d531cac35c467f8e5619fa30dc7170c3518f638b863c8c5b1c9c31646938d521a4a342c6a90d0919be354866e8d9f1b9436746bf8dca1afa358c6e50d61196637286588e031c2c38046f98e161be235ec70b0d791bb638586ec8c3b1cb430e46fb8e5a1bea379c72d0de51a9e35387088dc71a9c37146c58d4e1b12370c6e10e0d1b7e38286de8cc31c1433046198e5218622dbc7150b6d1c3638985b68c3b1c342db400d8c3a003230dc61b0019186630c800c9a3f0b140a6822b05ad346e0538da499bf0f3c7004c1f807a37425dfc5e51b212cae0278d628cf3013c6b0467380663552327c03f1a510dd6028837480eb012c03a4071809601c20dcc03d03710dde028837686f701441bd41c1807a07020dec03d037906ee01e81ba837f00f40df41f5809e07d20f6c04f03d907be02781ee83e3013c0f8462f809e348a0f9c04f03e510962e98424869700fc1a540e78076039a076c03b01d903be01d80ee80df012c037406d809601b2039c04b00e503ae01d80ea81d300ec07445158ba21452215c5d30855109e2e984268847174c21144298ba610a22fec5cf0bf912ee0268d1e821b0134086410b809a042a088c04d02210d3601f834c869f00fc1a74349807e0d22123c3051a8103e601e8d1a80ef38cc123803b0c9e2efc5fd8c87196e2cac022814d045e0b140c081e10ce619e439486e10c5e197432a80771bc6381c60f811901f2039c0b084bb19bd2efe6ee8df5039201141128c81182e2c74162811903f62efa6eece391bba37d60e48bee9bbb366c112814d058a07240238b1d16e607ec052811b03be377407a4d9b82b22a9601d8d9a8c9f091c3278bfb190e32dc022814d058a08bc0c081e10ce619e439486e10c5e197432a8aa5183e01dc71e8b830152011401d80e702c237d466f811501f212ee25d81689c7b0114052811701e92a9601d815901ce0284552464f8c9e38e60e48c809c4713dc015468384061a3c329c70b0d05193e12386530392193a6fac02d0195193e023822500762fbc60b814d058a0b9471a8b730152039c03e8df50e52193c33981e10d42001c7114e35822e38ae6dd81668ca707243294aa58126376c08a81708ca7091c5f781590076039c0508013004a) (ReplayFast.packedGroup 6 0x4c0674cb187fa108a653c305069532860cd8202993b13fc35c86fe866b15ac302432b8656005c19a4c818d2609c2635c4a907fa1092614c6c90dd213fc2d8840e98370ff42144c17820a04f2604c5f308b9301e2f9829a98070fec2134c018e0215425fec3fb08492fde37d867c97df0c8c28a4beb83d20b525f0c4ed0ab52f4e2568bd1820a12825e4c4f109de00aa5e1c3fd093d2eee1258e10976b163c0484bab83d215725d3c1e9059d2e4612885a89717161c3054b7d84ba0b2a5abc4e70aa12d262b88604967b0fd42474b378096024c0484b0b8956129257dc2fd06912bae70b851c956300c403742dd858a0b72554c03303592a6e0ad809b1c391906320862280af047402b4a8d844a0b9416b4a898ba206b242fc4f30ab51cb611282e51b9a1a9416b472b870a1c4a37bc6f719b60d8466846f786ae0d6c66a46c38806127a350c15d0162042a343c5770765126e24d84ba8ceb17ac305466582ba039a32ec2fd089e378a322c4f91c4514e629a85390b9918f627d85cc8b331664302463b895e137e2e9860487cb12c430243e386120c1c2e6429d808e08ac6d04211808e08ac1628dc283bf0f3c1a5416f87f6108a097c6eb0db21222062c58d0c1101de097816f00ee072c65d4077825e2fdc65e814d02de08bc0228aa900ee07146268687164a031401981df053a1b0c5de80a90c8a0344258813b0c8a00cc05480d1096205646cd80e905260fec3028d4304221bda14ec6431a961894319805907c619d20efc1150232199460d82e9058219cc15c85e7053d03165548c4d0d0e2c941508bf7029a08bc0228b7d014a046c31d86c3177a077c04c809d1836330c1af8cbf006e144c14e81f7018a06ac0b4802509be13646628df1198d0a7602b83e51b69077e5fb8aa9189a1a1c5928b7d0236077c09b829c818b046c05280450cbe197432d863d0c4a368c31680c3018a016407a83e51b920c541c486bf0d21077e17481de8c77190c312863b00ae016406281f7062a06a42898cbe8d0f025466b4665822a046460d80990cc919d62d38cc28c330f6c1a843e587ca0f8c6ff45a5803e039a19cc4210c0904c6259856f0c0a17440d4412f82de01dc0978c01026205040a38be10132072c70a8bfc826304bc03b816f0b4a300409881c517d62bec11481810672186408a872b03ee06a42898c030b4e0d7c6044619806608a40c08645174e0a0c30c81dd03ee1bdc315c025019518661148181008e19d46dc8dad1b8237a406f81b7076e10b419f8517069e301a19ccbe115f62d2409b811d053b16742d1855f103504c660081cb17fa07145f58a8d053a0ba4098429d83962ff4174809916920a741148181008e0a0c05180db0c8619246a586190c3e18cc1798339036e0edc7108c068b4b025454681c519ae2faa14ecba703bf05640bb412f82de01dc0978095013202740ef8b371852341c08c835f19fe0604114872b03ee1cb463585130351077e0ef82290302011c16281e10cea19dc6dc8dad1b4e19846f481c50d860a7472280a50b4a18ac3438bab17762f42315cc11177631e22d2cb5717762e6a14ecb0b15122bac08c8baa825f05bc03b81cb025e05040a681df1c2a338a097c16f03960714114818100ee04bc14e8c6b19c62cdc2d28c2902321cac0fb81a90a2633fc1af8bee8b4b2ac417485a5172204c616082b90bce1a84098861b8b4618122d2c047014a046c39581f704ae16742d3808f1a12341c1df8dcd1b661b8430d857d05e60cf428b834b1a050a7603b816f038a072c09782290302011c16281e10cea19dc6dc8df31b5a369c3308de90c561b0c1db829d0b4a217c5448687182d2a2608a8645162a0464608485f876e2bac5d5811902d201641f2837f07de2f422d2cb0b1c8a029456e8b5700b205a41bf83e707de2e6a14ec16f0452060416281e10cea36b436186770d46370403b81c5039604bc14e8cb310be16946cd485f83962f0c16082b90bf609e45e981b706c60d6c1b0851717910a7614e81591c2a2e2c599466582b2383214ecaeb053a2cf2097c12f1562335c635412f8452060402382c503c219d433b8db91b5a369c33086a31bd21b0c332812f151239140528a9b005a2ed416f885f182f30440b483e50b4e31e25dac2c505b12e760b080e695372d5c0b483e50b4e2e6a544c1151baa304454d811716ca02a4016806d00de03341098d28825f00ec1db804b02b2024411c8bb5022a04cc72280a5025e2a245ce83bf1b3a2e6a5dac1591baa38346314665858a2ed46ea81150cca2eac0b483e50b4e2f425f7c5a71a0d2e2e14e8b8a96e7159430249dd8aca37d2385c5650c73161c2af45a584f20b720efc14d028630a20bdc5a50c0905be3858b1d19022fbc03b8c9d04560b140b7872d1c66310c311805700b207dc1bf817b16e6077c6568639013a305c71582df04ae1a7e04783ee8c73320464e822b0e162c740b7872d18862fbc719862300b2015c0fb817b16e6077c656837f029a011403b80990c72023c1db82570c661a8c659463981320fba0efc03306be329c650417b9c6618e4052829d018a05ec18a81a7006e32820b7cbef193a053464082c504561c2c58e804500ee045408c811b182e2dcc04c8d47188605bc34f825703ee077c6dc8df31bd218ac1db805b06fe0f8c1f78cac8d3f2fbc58e811b16e6))) (q (ReplayFast.packedGroup 6 0x75c028804d009e01dc0418079003e0044242872302e203343978747809a012c5738bd71c9209fc3b78b3a89b7178c26d8723977e1d1a26dc73103b612dc0418079003e00440278171019a1c8c3b386090b36135c26d8c1c8e87020c03c801f00221ddc3f08bbf02e203343a1433395e21eac25984b10592178c2fe84b70e72169404380230a8a150c1a586090af211e422e83f10eae008c008833304c21fa43c087b10fb11e06028804f0f621e043e48cbf0ffd1ec613085df09d21ec23f4c7e90fd6139c2ef87b1836a2baa3d5c5e3096e173c57986048eff014402684ad09451dc63b88aed07022ba23b8c383070a2f2a020c041085a0b2404380830bc617f419d84d10c121dc42e784b11ad11dc621684788c7312cc0ec433b8096007c008804d1cb612b43d84041885a021c041804109a21ce416485a503ae0cec3a484b90e990cee026833b1c161d2219fc0f306772ffc5d4827f17e5075e04280210371010639c82c90b4a01440268e5b0bc6075c25184a5096e0fc40ec87710bfa0764043807900a2012c0118011009e0fbc19680410ec21f543e0805507ce2c9c59c81db062e1eaa020c1d908be1d3459f86c700821b4c2a18d8b0f910766028804b004600442a28331075a16841d941d78592178c2fe845f1cb61ce42f082610096008c008804f0c0612ac19681d70efa1d9c3ea87c5062a01541f987ed1646076c3fd41d78956396c0118011065a021c03c83ef0c061ce42d2804b0ee2075c3b087c100aa15141f387d7062e2ce20ebc02300220cb402780210082151431c87c70356076c5814041885a021c03c804100460044027804d06920fbc196831507ce30145e58cc11a16052c05381d703b20cec19f8d9e8ee310b404380850046004401087730ee215142a1877f066606e43c08351063606d41a08c9e967f2cfc6614b43866206ac581c319033a312a579c5970c111f2e2f184790bf918e631c87ca95e3159431c4aef8c261d32573caf515ce09fc57847ed80a2013c4ee85610fea138c18d870d8e1a1b3c20747db8096007c008804d0f63034409e47af8ada18123d5c7db13ba1f5a3d4cb511686046456a47978a021e56376868e8f1f012c02782511ca11e2e12d82728f0f02f409e47838dc237323b7c11d173d1d960cd819d0f291d560ce8e4e8e871d943f681db0e450b2616482bc8e47013c57987230232046c5a7472395e6012c0278ad1022e2c0a2a0c6cf0e4617da164c5a5010a01440258011009e00842e781b90592195417487390a821e1c3a181a70eda1d540ce879513ba1e5c0ed856d0c0a12cc256878b0f1e0da459281ff196d1d5602787548e870ba402787a919a9150632a82e90b9e0a84025804d0a8212c472d8605027a02f43a187a90ede1ddc6e5868f0e0215b42b785651afa1dfc3b88aef0f051ea600880211cb215d40d6474384b6004401081f7034e09cc34787010e861eac2b6856f0aca35f43d787a90f622bbe2bc84e706d215323d5c04f03361d565778755058a30f40e48c528eab31245d78283186d1d0e3d5856d0aca35f43f487ed0af21cfe27381db0a9d1506025801f0022013c02680d1027a180c25984ad04361d2412d854104e2066c39845418d1235e43a1873f07ea18e42f1860d0eae12dc1b484888593021401081b90b4a0b2439787391cb6007c00880cb00f20a8404187350e761d2407985411b7a05c45eb4541802200840268ba3036a07143aa8ba10a8206b26dec283038a36f272dc051009a12a472d42c9967e0b2439c4b3f8e5e1cd4060874285931d0c397873b003e00440658085004206e415085a51cd2098402687350e9209cc079868916762cfc34b8283059139a63a6826105421cd413986910d9e330c72687469ccf066c0ed8e6586d2313265fc31b03b60da465f4e638ada15bc2b288030f9e2024730c4e703b6397e1b485509cbb10445f4c27317cf1a4c36846558096007c008804d0caa04da577c04b009e01345778be703f62fa272dc3fd09493966025804f009a085c10e82e91caf180c09d4e5587f234822d2c0830b49394e25b860c8a47148c2e64bd7809601345eb8b3f023a2bc2544ca89043939462b8821a97b3076c165854f0e021a6a5a0c19d19892bce025804f009a2bcc5ec811d1681393e27385009c9b01440268e4b88061314253463980a2013c31c4e49809601345ed8af5023a2d0a3dcc6130f71391e20184a49c831efc30b87fc9c7717942fe4afd823a045c57e4e338b0e16a2587c11b161d38be2f5860c9c5708ec0c581ba9c4708dc70e44358b5616c421a4e218322064c2e64223808e088c6e64e1d830606ea269c37706fa12ac65944bf89a612fa5c6c09902b602425c4cb8d06be2e2270bc3dd069d38462b2855a9c1b08d41038dff830a07b25e8c40317a137f627385049beb00dc6fe4dd787060e0456c4dc5857217f26e1c5630ad20dd26ddc3dd0c1136d604d809315bd14d621f83090c1214d41a54da1870601626cdc54b0afd351e05180a715910e961d2857100e1342601b802a9a0f093c2bb8065043505fe111817f03f20772681c15d016203ba67fc43f19c70f6c1a74ca787aa329a66dc1451b5e037a109c21319af02540384cd58432086c0998714998f09941674cc589ca1402661c3f308c2104265ec6f30dcd32ce20184a081ab02ac08540cf81aa) (q (ReplayFast.packedGroup 6 0x36f60c181b89b3f067c2804d998af21f0a6c9c237037d362e01280130359352e1988b9f065d351614581bc9a1b060c0de4d0b9b86157267cc09700e51e060c0878099cb17ac20184c508a533562628cb297cb00cc0694b0f863637f257fcaff161e2f92660c2070a2632fe0c281aa99770ff42504cb785fa193a5fcc52b0f9119e60c586788e8b1d140e48bf8993b02a414680e6990b17042dd85c71b1e08dc0dd4c81841231f6018806c98a7174c625c5cf09013126257842898830fd42074c3d893a043261bc1451b5530b60d3851495ff047408b8afe872f0e5c3024c2b82a610cc06e4c1d8a2606b2602cc0506c60d846854c059a1a0d7c6884bff89560ec25fcc1c518ad0b6e08e805881c3038432486a505b52fd62e3842897e7120423f8bdf895e0fec21446e3897a1b8c3254717874e1c5a5ebc5cb0b8a11725decbbd06b60d6467c4bbd99de0d8c6764bb38f2a141a574c5ed15d12ebe613835918452eb6615835918591d2e2e885731a4d1cde39b874a97530d8c6544ba58bee187438c46ad8d5a1aac6a58db3000203725d1c5c70b8211625d0cba1038a073465a85a719112e866238c7b0392169c62e4b9f895e2ff25c9c3931b392d3e1cf8d9c96130d5c6744af995f22f7c08d8b0895f3047408b8af8968717443d74b3f8a1e181259dc3730ab51cde00786130eb1022620c8476803b022400e873696730bdc1b54a8d895218123a7c19f1b911d060d085068e6f15bc2b283768e671074302400f8e8217ec3a0803f007a003c00d873708ea150c2a28a8d0e9e1ccc0d6819f18c2072c6204b2789ca13fa591c25105e12c6e1ac835f19c91cde39b803f007a0074007835906be15141988c9f03963392581c35906be2e4a3ffc5750c091d063a087ff0e6d2bc62ce8d7c8fff00fc01e800f00360d6465581c50a8a06b463b47418bc61d023a9c42f17591d1662081cd19091cf6667827083af075c66247378e7a178c57887370e821514399803d001e006c0d6874f033e311a3a0c7410ea61d2c23387448ea700fc01d83fb08b11d063a5846d0e811cde3ff82b70a861d4c39b4af3836e199c070473d8e7a1d2a578c5fb0ffd1d4e0da875295db12b43024aeb97ce372a574c03d0076099414f473d8c2e1cf2546c75306821d123ffc7ff007a003c00d8545035a2a346498ae7838a3192546c00f003615140d685a7100a00f464181cd187520160e481c518a11ffe3ff8737054a1cca3ffc03d00760a5a3f6c14715191fae2e385cb03291fa60fa87e384ca0b423f0c15d088a03a23ecc0d101961f5e25884228fa3005c00e80230052347421347cb9a8a0d2a3e4c3dd0695158e27985628f8f14cc70e47c585fe0dd2171c14705c636623e1c5ed0c151f061b6857d0dc21ad23d8c48501f51eae0a98dcc8f0b10143c1c30d0b991e0611481b68eff054407046518296029c08b86508eef1e0c2be4775865200cc28a477387b2154c18683768ee31c0436d476f8df61a223b4c0e9053d1c9634987250bed1d9e41e8817018221fa3b1c03d0376008404847618b161d7e2f486088ebb0fec3abc5f30b991d2618c874789ce13fa2d6c5ad0b5e39723a1c5ed0c191ce6201849f194e1172398c31709fd1cbe09d8139005a01c2391c6bf0ddd1a762f984528c73139c64e854c8b4b139c37386fb0a99136e2bb806b0435135e0188074867f32341ab8c8e8667139c163c50103af320437840778f1e010639d873904c22bbc16485a500a2012c02780410f0a01dc2e98e5b0fe203343e78af11012076c1b48bbd164a32ec13e8055058e1dac34d84b10c0a1c0473140cd895e174c71a407795de01043ef807703ae1ff43c2873905921694028804b0ade03341d884ab09661fc43b580f306662bc4404433384c2013c02681db17f22fd45d284d704fa1a72066c56f019907662f48d9283af014402683f107ea2c2c3f840cd8f0a0214028804f0042169c2cd855f1012076c0dc804f019a14fc40281b518fe074463e40cd8fbe1e140118011009e00845a1880280ef16941648aef0e7201043e787df0ffa021c042807900460044010832d07de06e439740418e720b242d2808700f2012c011801103ae010403b80cd0e46076471d8e4d08be18e41f7832d067e1f543f387c507ea0c5420783330d8e35e424483830ee2136c651472f87ce0c546518bcb09b709fc674433f8592010406687230046004431c832d010e01e41f78021067e1dcc3e083e70a8a1f5c0d5831709b50cfe16485a50e72075c02080cd0e46008c0088639065a1cc42a2833f062a0c643e3433f802200842a281ab0eca317c5d9827f187d076616480410e461f2a066c07700820b240eb87390b4a033472d8bbf067e1d8a066c2c9010601e4066876702e207642d382f083b307643b0875d0046004401085450ed20cc40d5831909b7067463841d980a2012c011801107ce1d7c2a2856f06620eba066c0410592075c39c85a5010601e400f801103b205c4066874701e62bc43a1433f810e020c02687e109a20cfa0ecc2c903ae16940258023002239343ba87d103b21f0c02a8315065a0cca0ecc4ab03b10cce5748b2f04fe2c6a03bc041010e01e4028804b0046004402684b700ee396c72684a30efe1dd43f187630fa212ac19683ef0f86015418a83e7167101de02087390592169419984db0e92) (ReplayFast.packedGroup 6 0x1d0c3e1858d1656134422485cc9f0f13145e842ab92d20aac4aa49b58bb6175c4da4f8588da272a7c1c47313ed3e0653483f5148d25fe7bf899308da25fa7bfc47308e225ea7bec47113613dee44f846d11093de6158882f10620aac4214f2f81063cba798cf311ea13dde13582ce9eeb3dd4236847311093dd67bb84711ee93dde51b846b148d3d5e1f683b09ea7013416842b19ea60ac47ab4f7588c6296a666cc95039233327b9c3791ee30f5c1ec8ee29edf12247b3c0f11ecd3db623f84229ed720ec23488369ed30b44169804f04d53d9e25b8e969ecb013402782d29ec70f7c69b4f6187f63a720bbc079010605dc32a410384d600ac08182d09ebb1f8c0818f5c9ebf11ac4434f5d8fc63d1407f80e89eb70204268426b84d609b4015419589e20652423c2a5108d39ae6b882d300fe39ac0bb813a9eb30b4c168804f0b8a3d2a746cd5306f23a3422e42b185620a8c4294f57854a269a691c1391a4604f27aac01500e13d4e15382b1108d39ce73983b29ea3272c1518a0e9e9f057c7974f4d87f226e27a5cd7105a63d2611e860a9e8f17642ed89b89e8b09942f68f25053d3d0e26883df0c153d0604784d09d4b099475285ed1e7f0b3c59585cc9e7b0bfc1bb4f3b854e214279cc4b116853cde0b682ee8ed309943b44f35833609c23e5c4f109d61f2a799c3fb08ea108a798c2a705622682797c08b1ae13cb66a181a68cf3179c13282cf05a219e407f81030ed11e1e02987869e5707546634a1987f6286236ac6d50db13c4633f871a9d4f15bc6b04a1988ea3a9a00ec01d14323c42773cee7141d3ca65348617140d3c9e0138017019513d62f884f50b993c9633c82ce9433033450c4d298ade34a2791c5c9059d3c862358a549e371a3435c82751e36141278fc035065d3b2e2b68eca9e3b17bc2e64f1b862202f42144f198f2e09da26fc4a909bd3c5e25483fd1e2b00dc0198428985b15b46164e8b9d1607ba789c3f912592e462b88b909df73bec7274f0184b61cf276bc3191dad367e35c8d9e942b29d430b8a1494333c4c00e8a190c1e3ad41ec858f1e020df250cc56f14313c4e00e8f119cd20de2787c6130c2a2822786c1b90a793c2e69f8dfc9d1713c47454f0987ea3c1e2368319081d3c1605e82749e0700dc1984c29863630a276bced70d9a103a780c02903dd3bfe040808f04ad3bf601281ee9de3024c03644978bca173200ec4970c063bc400e4efb8f2a3b7200ec56f003a15c4028860f1d6a0f642c78e6301213be60ea8b5697d32fa420a4ef786361d1a77ac5e7056e0a62779c31b09fd3bc60838e319c621282776c4e91dd93bbe12d8eed8bbe1872485c90b0342393a775c6ff0d722d024abc5d712ad3ba612d82709dcf272c76d894a9dcb014c0904ee38bc61822770c1a11d9f096c767868f1dbf0a941384edd84b60a8c1384ecf89ce3b3a76dc25b054606841384ecb985a3b2a76cc38d0e46141276bc6ed0e8d3b5630485790a993b4e39187469d973b2c1bb4ed1805e01d23c1c30b0f053b0618d8ec09d9f1bb42804ecd88ca11bc52a4c2d8052005c6164ecb811e020412b8e8e985b0c3417f8c2c9d930cb428a4ec7805e01ba46ac6130c2a2352762c79504e93b0e37786f10d261b3c13a85b508253b06587872307193ace4bf8e818c2625ea478ceb30c263a0246cc8f10c2e236275fc9f30c2e28c2747c3cd1d1d125e738860d092e3af62e282d09d770c6c6ad4eb9860a0f541bb4a1994323ad275bc4ab1d42181275ace490c193ac62328a589d4316fc1674e9d8bd61732748c165113139ce1be83cd0769206e0b2881a943339cc50c84b31ce128667508a191d2239dc73e8e829d1b02340734a199d223ac40ea83671cee1d8430685d50bd617b450c86130c2a26844fe8a0d1416096c1f984e91d1928667598a190c2e29a453c89cb07ea13a412d8e8c9433281c50c8a0f1402269c1fa8e9c9d67286c30b8a7a9d6339dc4b7c96f0c2618544b4496f9326185c4b74eaf804e3ab600b80d09d57005c0d64ea9861a0df2753c5e508a53a962f686109d471b3c3774ea18c1e0f6411e81f500520df274fc15d0162043274ecd1904b613a46b94e9b8e361a2c36482730b6a10423c2c78506f93a662f180c49af70fd459e8d7b081d203e060880e9d27139453b4c0198021b6a748c2511d220df40138e931d2f0b442e2860c9d2b18142df82d09d2704340ab82ee9d230fac747c3d90b51360e5be8d831b913a3637586ff0aa13a2e0c285149d1316f43024e87834a1452742c15701213a0e523861513ed3a0630a8a0c9cff030440a4e7d8c2e184c4fd4e7b831608ec0fa4e79857a0bb273bc5e30c1939d630988429ce712ac738ce6d0c0939be2e886049cdb16e43064a8988de11844c247c1878a1f0229ac4430a690a760a6829c8423053410848058bfe2a2225fc3bd097d0b7611582dc8f63072c402414f829e1ec23aec5d30eb90e9604b83a48e130f043844dc38952370a6a2c18d1a89330601b8cc0987b057c61e4c81812a32023f0c0b10fc12f462568bd08ccb02c43324be18ace2f82642c5271909126e0af849a96571554595462f847618ba735ce6300e2005400b81ef011e0dda734c3d90c1d398e03f808103de397601483769cb30f7c11e80909ca307140e48c589c9317141674e0b8342080a6e1c1051975)))) (q (q (ReplayFast.packedGroup 6 0x1e6e7ae80c3086e3d1c189846507e61e6c48d89c912160764749491b862610dc1f984651dad242e12d82a717491e6e1f984651dae264221bc0c3001e227a189cf59020a030c7ae800f148a291c4988a37147a26c42738f4707f225ec0d080d984b60a9c39e40c39eba3d6408280f1001e045430980d90186223c7ac810501e222ac1f984e70626378436c86b91f6a242a189c3f31286270c2f0825b03b2187453686e7168103663098884818726144c5879b132e256454483f30972378427385e1149e10dc36c831301b21b2c37580c319851d064e58fb91dcd1c362f687e30e861b1e30580ff0b1a134235fc10505a10b1e5958688801f0b1c7ac804d01fe35f436e800f0cf3163c6b584639e6e0242163c2c708c6150444c44638a82185c43682c788c63e1c7d4891b0b9e150433c8f7314321b1c50c86bf058e240449f89310656067c38642c794321afc163874103420cac4b48fc50de21a4c3868fb692d330ec4e0474194321afc4c3897b06560674386c31b06d206a463746bf924a3b6c50e897303421a3c18c86ed1bf90b1e273891d13da25a44fb89a11406068418d825b161e0b1c377845f0d9e3102231cfa90b9e246c33c84631292283451789911392068418b86be88c73ea42e786791236139c386899d08c6240449f893b1212096c2f083f9062e1874373874688c7246c7d485cf0cf2139c386899d08c612c43a089c112aa0da40d083171bfa3b6437386f100a61bec50f86930aa203c40ea8f048e83246c7d485cf0cf2139c386899d08c6150425886050e823dcc5134c3b930e3f0c0d08edd149b1e546fe4a27835206745138369033a09142d18c58944f3bec4c3499d924a3b6c51089a9144e3eec4b9474189ce24744f6896913fa268443481a10bc20fe412d83171e151c362318fa91875118e7d4891b0b9e19e423186c7929228345228a2f1322272418d81a10d7f3b7434786ed0e81118e363854112363ea42e786791ee6139c6e18fbd03520cac7708463120224ec484819f1a25118e18c84e70e1a1d1c37386ef0df61afc2318369149a31ba231c46314a11c3618c84e7133a35ec1b4825918de06843864ee1935225cc0cf8efa9b8724744b489fd13ee26840d08d12886f10dc245499d94a2289c1f9831b13390b1e2f185fd05420b1a689c25b09ce0fcc2f08fc08cdf1bc43378d12933b06742078ea31bf9246e48d899d0b9e19e42a08a191b8605dc7a74d738bc20fe46b94e6b87a213426e1c91b133a30ee258810507fa370c72d84a5099639aa4fccc51039230ea4cec91b09623a9a310c6210dcd246e363891b0c2e21c430b886912cb0fd469146c79f521b1a48dc6170b9e27e448d8679133a3b844b24f4f9f7e3d3c73b4fc7820a3d6259ec36916793f1618b8dfc9db725cc4f68edb13513ede7db897a897b18cc36f84bc9f870c5c5134fc18c3a1b9c7274fbf9cee1b742684fbd947a25ec51b89b11f6e3eee1fc8fb98bc2096c6674fb7926227dc76d89b08e1b261c4aa898112f60fe42f0846306321c327dac25b0bc21baa50cc5e509620fec23a8f33084a00d419780c705fa28645ce84588d631ac43774d739ae634627d9c4b11e653c1616a813d04b23c127d8c3110a09211e15788469f5f139c2a74fad84063eae34286f09f53173c71c4fa783420cca7d2c54f09ce13a450846d5836a147221bc6d5086d3e8e1eb84d0967b2cf47d0c7710a993e7e0148408949f293c7c74ef986d20e22756c1a11dd135ee1b4831b188235ec36680f10e023be416a4d2388da3b5a5e9c5e31b891b1e08284ad0d8e2f4c25282d10992132c13683771d5a348a7cec3e306a1287e6bc86fb143d15062a285409f373afc7ccc61513d93e5e04683ee9f2b15e425b8ee29f27023c11e8f898cea13443074f67816a03aa7a5c5791af93bb61eb83789dab10142e64eb386ce0c441d54b2b9af2122a443c463110d29be233887a949f1b643658c40947f096c0cd8ede8d8f04143634a299f1a00c409e4a1f86d2348424685b1096e15342bc8ee28d8f172c168467984ca3d1466387431afa19e459584491d3915062a084ad168518fe1eb837684c712dc76a40c384c618fc06145418e963ce42a0897f1d66287c30986c712f1287e4b9898713220c541fa8369147d1b1e4c5899707ea3e4a247c4891ece123a2a0cf890e96287c2a086130d8e270c53787ef1e5228a43f8846d062a096c5a181d914da177c274870d07e63d2c52946c78c263ce43638f7b07ea184c7c988aa8d8f184c43c4541943e1d2c7c48f390a82272c5188f8114d229ec12d83150d8e3dec6204a4d871a07f42a846c794620da43638d79091212dc3b08eed14f115062a089c1127e11c412d85db054e28ee2fb871b0d163cd22a0cf3907ea28ec52685db054e11c418a8541188129361fa8f7d13920da418a8a3f881e35ec36380f11af23a5c25b8488947728bc4d4847104b6176c15381d9145a13a45d24a1f8e963e2479c873716863e543098e7d0fbe26dc51f8a4f143e096c0ec8a4d0bbe13a47b783f914763d2e2f586750c1a3d2c1ef84cf024e35b27b7c3690dd61b647b74f959e7221f27c8c3f506d211b418a83e71f213dbe7b78d209f270c541f383691f23103c1c486bd0d993e3e1fa848a9f1b04e409e809300e13e2e00a802906593e262e887e31e8a331c07f85ed04ca) (q (ReplayFast.packedGroup 6 0x66c0e94997833637224b4c26712d12646046834a887b10f42e647f788061fda3e6c7cd1ef51ec60e687b093170f4c1f7496984d200aa4a7c3d107dd252e11f81ba928732540e28c66925b1c6c364840f18820fcc52849258be6101c13485cc92473e144db491b921627ec2368a0e921711c47c148f188da29ba3d8c7b11905201e13785cc9007210c15788729003039460447fb815a02bc2e6429984d20a623fcc4b30d0d1fde256849e8fe7097412d89988fdf02cc22c4211830208423f2c1b514f11f562c3855c8fa7174457647cd88e2208a3dfc25b03421e6e5d982708f332f2c1ac8bc68f2311645ce84528ef30414252426b861e09aa3b8c2fd06991d66014834c8a9b139c2a6474186d2289239ec71b0bed0e2618b8ed3071103fe07f8f2e8d8f3eac102454181fe0b42189c58f0c15040e1fc8cce81b30fd478940c39e920b3a00dc4b10849003e00d854101b229cc3f987f5001e29d406185d31e1e3d6471c831303b203c40828a2b0b8a17ac5388a6306d20b3c52a84e903aa0fe408140d98a82003c00d80d90c2629fa362c2b310791a060c28d84891b16d479a40d98c260362131c4691471036600d800f0a82030c40188010ba6265450a8f59020a38e418981d914d628d42f585ed14fa0da452f89cf09d2096c6b9401b801e006c2e280d904c61fe43fd868086273d6430580ff0e79098e36280c30962036400d82650b8a09642e5800f1f8e0c4c3638f590c1a098c33a804d01fe13342468f3b08520c4436d81a10ef219e236dca4d04e11b1e36286150626139c06c801b04ca16fc12c800f1e62247471c81a11f3609c434786ed0e610c4e7e380d90036171400787930f220c4c4b746c5801e227c06cc61301b2003c403801b10121714340cfc711e20c4e7ac860d0626098a2dbc1a11d8a37f2246c2651eb2048c73c44379dda3a32158cd6b05e1036630984e70036171400780c30562036421b8f590c1a19d402680f101fe12dc26685790b6e1a042a6877109191a062e2860d099a19d41b480cd0f9a19e22dbc7ef0cf110de7c382b180363f1c2e282639eb21b1c30640d9801e1e6c30b8923003609640d08265001e0ac4199401b8186174c3ac86c50b6e006c4a481a10d7e299c0078a7b14b20fe42ec8f5d03b2272453b84e501b1006e06185d30eb2098c27385b701861afc3628f5d1e8e006c49d893f12120fe412d80cd1ede2492081cc011a41006e36282630b6e3cec36281a10186040c35f84b11ea6003c16882cf01fe07547c981ef003610dc36d868104020904386c2bd05d510de2e1873d0c15098e06185d30eb21b142db800f1296068435f8a6909ce296c1fc8f5d1396178412d84368207003c47880c30d7e1b142db84b10ba6003c27387410c2a24745018e3903423e6c1b4870d07f617ac08182d11e62098a386c61514061c344fe83f90f311d0627380c30d7e1b142db84b10ba6003c4a581a114d238e451883690e820fec2f5810305a23d44131c0f104c51d0653484e714b61c341fc87408d8b16dc4c880c30ba616dc48082d11c720b3c0ec810512e607544c7898706d23bac5ab4663896e183a18ec31d085116de30985b689171b14331410395d21d741fd84b10ba617cc7a98cc71e8a122c752819308820324211830102051e7e234846f125916de06185d30eb216da131c6db0db21bfc131848c8db71ae4346827704e202f42d98fb1085116de7ae85b70186003c168884301e2223c6f086d90db61c0445583f909ce3ed406682cf135a075472f479b801e25ba3acc3fb0bd63cfc33a45b7801e1afc44b448b89623d147ae83fb17fa110475244378b6e1a4c76f40c38a82030c21b879b14e629044c6879f1eb203c40828a6309161d644e2448b87ea176c12d81d914e213a43758f6f0db228ac24584b30ade12dc738479f8186150478784368f37184c21b47598f363d7239ec58d0cf110de061800f0a822292061c0c30bd63e1c39e8759086e1efc7ac860d0cea013407880ff096e13343cd879f1292240449f890909ce0fd42ed87d28f3f1e7c3fc86788f3f139c33c81d90f221f943cf87f703420fd42ed825b1a7e33123e9c25b1ae91efe39e87590f471854435479993423cc42ed8f00886f030c39e85eb0fa61f5421b873d001e3a0a3acc0c31f0e1cf42f5800f0ffa252c5348f810f323d64306867501e212dc26689930f36122c0d089cb0db2096c346827105421d623ccc00f14f6139c3fe89930c1618342bc858f096e35c4078848b0db21b6c34687011dce3cac2a7473d8c26030c39e800f0f32240c4a784e71f0e250c2f58f590c1a03c425b8f8f1b3e1b623ccc0c30e7a1e6430b87be8f331cf4061891b07ea003c2f58f590c1a1e6c33a804d01e203fc25b84cd09161b64346879903421d64150827104b61e8c33c475985d60bb411c875917191e663cc86788f7f246c1fa800f1f0e17ac2a087bf1436182c30681d90b1e15e425b8d7101e2122c48586db0b7e1c0416781d51f49246e0078f871e523e1c3f887ef0bd610da485c4e7140e38e430589f30af22cf23eec4cd0c111cf6309873c8f3717ac30684cd0c163d6407f804d15d219e239ec0c30bd6003c3ef87dd1cfa10de7ac860d062703fc30584cd0cf1030e7ac81051eba030c18984371e8e1e6c52c893b130226e452884e70342096c15383f50e79) (ReplayFast.packedGroup 6 0x2046408881508de20723d1c6130f451ea657a87a8950b2d8c5bd81f917012a0e221843b0b9927e6223844d1b1d208e272851e901711442e648059046202c060881e8ce312b44fc46239bae2e5a2ddc5bb17360e1456f45bb870e0e0456e42f585ea173c12885a70b76073c54145bb85ea09441ac85cf0ba2151c0e281cf0b7614cc1608aac8b77173c7e142f58ba2173c2b886230ce20bd41f0835f0b3a16ec2a342f58c4619c41038571100a19c410386230c0217442e785710a8e169c2ce851714de16ec5428aab076a2b141ab822d05ea2af2541c2c1155d19c612885cf0582283c54a4623841e188c338835f1e5e2a5a338c623041e0d6454c4623841e090454e45bb8c0216ec0fb82071f82157455b83b5154e2aec1ac822d15662a0c2998eb90c462a8c55a8671030207723e0c03501a50bd675c8ac105ea0e143e04fc580963e8410e4fc385822a82402c5d10ba608747818029002e2012797c0311e5d3f0630085d10ba60cac01b83b105fe0cc2541c3e1076a2a0c5598eb900b60e0c55a4d9b845a366a7dec0970746253a7ddc0b702153ee61fd8f1c9f6f0fcc2328410969b15cc7db47b98c2a1ee257fcaff16993ede2578323167938f6025804f1c793e86008802103591ca6025804f0e5112261b48fa1091107ee0fe81fb16c1349e2bb8d268ac7014402785629f6301541c74b058096013c10d804b0022013c0108575035a085a57ccaf91609390e027804d1c853eae08c81689f4b107c1984f9d9eca01da253c403094d3e6e014802704dd3e5e2b88d6097eb12bc1918bf517dd2776027805113b93a1e2ba83291d0d3e3e10e809500dd3e1627881a317dd0b3616685cc84bf13145e640bf84be02fc1394f6f9f0a3dba7c3c82f1097212c060880c9f0b3da47be4f838c2620ea7c0c61312a93df615082ea9ee700dc0d640dd8146054c06e4f6f8b9e283a7b4c59d1ebf16e43054a9d953a169c5494f5d931a06744804f51833e066c4a24f4f8b6609c247dc19d11f53d365c8800e9e9300a419844638492118a43fc87f08de22627a3c065043d3d161d08ab09e7b189402c4f3b899a0312797c5d10ba62fea4d3c617134d296e30b8a5a859709740ed82ca83d707a40f581aa8dab177c36a4dcf9b9e2672795c15b02ae3a5a794c2cd09363cfa789c061043d0f962e983e49d9f067c7674f0b887e091a782c30b09320df2780c35b18e9358e00a8d629df712bc1918422971b0f7c5c64eeb8bd6133c306485f87be0f5c42f4ee782be0b42770c183155135d6301821a8c4312c46ba44ff87ea139c18d84ff06d218825eec03508452f6e01a80ca94df13cc5374af597ba2bd408d8bda9dbf12c42144edd8b0a217a5eec11d15e908f611e81f496b70f3c1a74b07895e10aa57bcaf70236045c5834af795ee04745ee4b05960a2b6a5a6cae1169a04645ad4b47968a04645a94b0596aa04645a34af5960a045c57a4995833606744ca4edb837e06ec1488d8e9daf029c06e4a3b88d617641598a3a9dab0f5c3e24ed38a4e1732762c3cd1e79338602a882c99370584076427f8052009c137830084fb09f4647828319c109f613f827d19353a9646581b511d93a4e0c5823b037129460588a509d1f0f54182835099b3159c66c4e8d8796160a741c571043100360068de09cfb02a40754e79847e06fa72fc0c10f153786143828902a203726e1c4ad1ac1367e2f58609098a36161eb83749af7172c2e284569aeb347421145899d1e16242ad4d73806e28da6abc4c50fed00ee01d8f69016200aa69fcd8f0379344e2998d2c81ef35141a88f9d00520a440de40a5814a050c07b419383e207b40c9855a99df054c6ab4cd989da157265dc4a91975334e0da852097cf372c5f38cc28d7f171435f4ccf8bda0af265cc403098a1172658cc8f0866325a637c25d0c39319e65e851e98b3161c5f04c4f8b920a7a5d5c56b17550b760a682dc94df159453747f980d61fe23bcc4ad0ef12fbe2b98bee8e5b12a465843af828e1cb21d6c3af0c060eb2127c145143d09261278249012116562f485950c1530ee1a08cee981303046e54c018c1608f406182d3016e04325dac58d17692e3611c8b8c979711c42398a44978f1574317853c967b012c02883b2965b038c22c8a0708ad2cae2e185c501750aae79882aa965311cc3a64b1787ea104a491ca1512452ba61fe840102252a260ab811281a300d40684a2589e22892187c405061d29fe2f98ed494fb25ec62089868497087410f824b03e9283e40182b5856a283a100c1db040129e60ed89970edf1dbc2a74a7586420ffc2144a6f8b0a1572512c56d144928de0288a3694d729ac65c8b2d03fa3172535ca6b03f207fc5944a6b962e07ec6274a6980f2021412b4a67846a07c23abc4030ead2986616837c94bf30b41bb4a59846a07b2529c07d1f2d29460ae80e8949f06140f94a478fc60af251ec07f011e0fbc2d44a398ada13b42ce855c8e83294c3a08a60946f0bfc0154a3585fe3a3c1ba4a319e7620ea513c37b09de0bfc28a4a25802a00a47644a1f8146037250dc251043d28667a689c083bb152c0ee4a1588e63df2135c5cb0b9209aa507c2b31061281e1ed834a81fb03f409c81590175280e1b883aa93f7334c1ab8cd893f3040425049f78be225a42e647c18a961f023d8c7b113f1273e2398f5e933b))) (q (q (ReplayFast.packedGroup 6 0x2b720bec00b011e02d40598027004a2a040e48acf02fa2b6c29b835101c606f20bec0b11592002c0e48acf15ae08ec56882c50a5201144fc83c90c661a8c0be8ad505c20b620bec0b3016a00941478ed30379053e26086328017002c56b41218a9215f2005c0b11592011405989f9014200940a6800b03d6369c09083b707ba0f7c1ec863715b62b8c56e86b7090a053c17b82c502fa0dba090c00b016a02cc5408523003e0064002809103d6369c00580b11592053414a8acf016a02cc0508027004a0a4c17d812115ba0be429d866915a2120c5b14121804e002c17d80b1159227e40a68295159e02cc05a801f00320014048829303d61a8c6d380a1004a2a04108853b15a2181c162829d05ba173407d82d9050a0a0427184870dd6195c173812084232a042a486070b9a155410842fb801602c4564804513f2053414a8acf004e02cc05a801f0032001404882930c6e1adc0f58da7014200945408ae305f62b74242814f058a2b4429d85550a9217341b782f715b6114468742fb95920be41be83770956128217cc5490aae08461088ad085272a041498ae3078e0f0c56d8add1a1e134c405429385262b6c1dd8adf05f20f0456e42f987da161c31f4293889e343a0f5c00b01622b240a68045016a02cc4fc8027150218cc0f58ae305260eec1dc8adb15ba113c29c8e8e8527009c05980b5001602c4564814d008a27e414a8acf0c66007c00c800503d62b8c56f8e1f16f509ee30385cc83d72a041e38adb0a721f220bec5490a762b42005cae501622b240a68295159e01144fc85ef0c2237343198db30c3e1b7c355817d085a07ac56d8519068a002c17d82f9036e09ec142828115aa187438c835b0bee2b842fd88a883d710b40588ac9029a009c227844515c62b8425f81df15bd05f60588ac9008a27e40a68295159e18446e686e10c3e009c0be8ae303d614641a68ada83d70a5456780b3016227e401280051d1a152429d8ad10f0209e4076417d852a2b3c30880270c322b6c0be81cb15a905f664d8295159e14640588ac9008a27e40a68dcd0c3e02d40598013004a2a0413c82930f0206dc2e68ad102fa07243f48acd15a613b40f58e0c8c2302cc05883cb07920f145718adb15ba356474745ef800a18442f785f101d9184657280b11592053414a8acf008a02d405989f90142009c0128a810b9a13cc29d8ad103020b1433b81e10a962b7455986331b4e03ec24186690c212ace05980b1004e0f2c1df83c915c62b7c56d8d590c9d19de02289f9014219dc6dc8da71bd203ec1e483c509062b6c6a98adc8a770b440fa4295816a02cc5408e1b052a0a3c2e68ab315a914de29b853b0b993b4e540800501da17bc7694fc3804a06ea70dc025037127e670d89f915c9386e5418221004a386a541cacf045e2b5a260c6df0981134e1ec855309a503a600280e88eb31d64540818d031e2a0c7e0c36315c13dee1df83c9078a2b7c56d8add00a21c12797cad3047e14b470e8aa29e0b14b47154e1586b22b6a6e3ca8106be2b64180835906c62b6c5708c850a662a0c1a64d47877e08cc6d94afb95ae051c565809915ae051c56580051c292bce11c8dc6958b055456b41dd845a0772356c533159d00163568adf1a8e2b6c0028acf011a0d8c1af8ae115b234b457d8ded0a2e14ac216844515c62b945638ac504622bcc56b4ec5888a2b1a71fc59d15c9351e3568cdb86b22b7a562c3c7158a2b6a5bdc1c915a52b161e583c315ca2b741828bf8956b072456746ad800a2b3c0e486358b4e2b4a0a0ce2103e9037e29981ba814f057c306400987922b92002c1410116001470e81bb1c5606fc56686ad15a209e40e68ab515ca011c1168ad3158e169c0538adf15962b140ab8d471b5100160a085170a5a14cc5728adb07920014563815d15ae2b2411980450c6900162968ae50a662b6c1e480df000a2b8c0ad800881bf01f404581b91d26060c56681cd15a638fc0e78ad5039a2b4c1748009814e2b2a002cadb08662b9428b814104f2037c32586af068a00140048da913f308cc56b46ad959a07345bd40a78116029c13c8dbd037e2b3429981cd15b62b4c07bc3591735029e56b808d01162a040538acd039a073c5698ad50b3a2b9411986ad15b614cc0dd8e2b01ee2b4421689f9008e2b8c1e58cda8d5b050411983c90d5a10cc571815f1592351c0228da88d5b1ab466d80470c63001456883450a2e38aa053cad70116060c6de87c71c3a2b6c2f8852d15ca08cc1e480a71592057c30840a7814e01140a0808b0c61382656f809d1baf073456944998932342c7824d0f87ba0d42684c22504662b4c572809d07a638225cdc5a715bd2e061f1834a96f7167456942238a2e08ec568823715a608fc572822104452d8e16280fa8447380c1114af382a20a0c0018db31b7e370400381b6800700040018af295eb2b941e483cb078a2b6c5718add14de13146a94ac595020ee41dd83bd15ba2b6c57189f91d1d2b060738ac6957b0b0c55dc115021508ae023822b1b652ade182864e956b073c0e28ad5051e2b3a559c1d1190a2b4a557c3011a112ab60b080e88cf7152c0bf867b0d4e366a555c3911d892a9e0aa814d15c612745644aa3839a2b32294c0b11592053456b45238a52148a489c091176a244c0624a9d86ae0d646874a999ef62a5e238847310f9) (ReplayFast.packedGroup 6 0x36cc6d682790006001404c80fb159617c405c8d1b1b8e2b54564826515760b8a05ac27901122b1c56b8151007a02040e281c9159a2b4c04e8adf000f02d46d98da91b82001c1af81b715b20d6428b8d2d15b502d601e809d15be011c0c08ad0811300f4044809d15be3f0401e8089013a2b7c07484451c2902265698ab515a6000c00280e7051e042201fc43f0a56385a01ec03f156a022456f8e1501122b7c01e808f03d5022601f8a8101122b6c2998cdf03be0c245518d0d14fe35140844089807a08ec568804715ae08fc5728221007e0f2405a808915ba2aac17f83911a56152466c832f154e00dc6e68acd1be605fa044c03d04762b4411f8ae5016a0f2401f80890cf62b32044c183011102d601e808f007e074456a80b50bf62fcc1f74089806e307201ec03d007e001454080df15be36c456e804901ee2b6c1e082f7039a07442cd8acd15aa2b9470e8dbd051e0a2c14882270a2e149c56b8ac70b9a05446d986ab068a0d6c1ab842d15c22b642fd808881ef037c56f803d000a0f3c04880230a66077a06fc0df1c2900fe56980f70c6a2b7c01f8acf046e037e29980de807f18d456f8ad301ee00fc00281e102aa0efc1dc8ae515ba08e4028809082ab2b4c0aa81dd15a208a410880471b6637043c082790006001456b8283158108460e58ad515f62b4a0f0c1dd15a208a456980f702aa0edc1ed83d507ba2b8c56e8ae5158a152c023877683bb0714566863515be2b4c0c0ccc106be2b6207bc0f715b505565cd815503c22b3c0c0823504ae081c0e28acc830305542ce8ae503c22b3c28c8adb0a2e329c56e83c5009208c4568818106be2b6417e8d2d069a281c77f8ae303ee07741b18df315c21eac762415583c22b3c28b859d049a094457282310a322b6c0028f7b05be084465383db15ba2b8c0248ad702aa18cc31b86a30d4e0b642bf8d9b058615245338ad0842300fc0488023069507865cd8517000a08dc3b18e15046e037c14041b19b1e06ea090c121021503a600180e881bf1d6406f417d839e2b342968e2282430b0c3f6410983a22b5207dcd931c462b3404e8adf01eb02e40e78ad481730a441458dc6816b0d6c570401989da1452005c2fd17f1000e540802703c22b6c05a8ac9016e02e400183b707920f1c1e08ae515c62b7424e837d0aa609ea001c00b158e000c0a88ad680072b5c0058ac701ea2b3c14180fb01ea2b3c0018ae3016a2b240f08adb003207245698e2919b503ee07d8ad301ea2ad207dc0f5159e078456d89f9047208d45728ad10a32011c0d8878081eb03ec0058ac701ea2b5c0a8822281f7000c57180f504762b4411f8ae5008e27e40058ac715ae054431b86b701f6023c0508025000a35440be40fb816a2b240f08adb090612743848adc81eb02d456480b9004e004c00c801f004a2a040dc81bb0a4e27da001cad703c22b6c050800b158e03d4677864b0d5e36b40018acf02a610cc4fc8dbf045618c207ac003159e09e40058ac702a600940de82230371000e0058ac70422078456d80f515ca14640058ac702a610cc4fc80a1000636fa07ac1c915a6002c563815303c22b6c21989f9014208e407d80b51592009c012804700922b4407a8adc81f708446df40f587b2155c0fa810906f902d607d80f515ca02d4567800b158e052c02281e115b627e40508019003e001411c81210122027456f83bb042236a2090c0f515ca078456d83d319b503ee56980b5156903d60058ac7016a2b3c0f08adb0792052c4fc80451c0902d607a80fb004a048411d823715a22b5c56980b50509048607a8fc281f7078456d8019003e00141e483c707762b945718adf047e387c79740f58a2e2b5c293852d01f6078456d8ae50792002c0788b2b158e052c02289f90142009c0098019003e00945408dbf085a10bc57080f515a6307c13489f70536347423e40f580162b1c28b8ad70a5a2b9429380fb03c22b6c1e4814b13f201146e686e1050a2b4407a82c3024239ea07ac00b158e01140a580a113f237343528de91b460ebc16b80f515960b7c6a4428580162b1c022814b014227e46e686a51bd2368c72282c51a3e04541d782df02e62b2a07dc1e115b62b941e4800b158e052c02289f90142009c012827903723a4c6f48dcd011e2b446d186e1058a03ec2418d0b06fa2b742a5858285030f3c56f41e180162b1c0f082810a66009c1a581e104f2002c5638025011e0704140cacf04230a0c56b41e183c20f6c571800b158e0edc0a980a113f20f5456e80491b5107860f08ad3004e0d2c0e486ac83c3084456f802706960d2400c801f000a078404e8af31c262bd2108c02706920844571843f1f810846013834b0a2e0d24203842d00162b1c4fc80a11502054c1de8dbf008a000c5648acf016e14da0f5c35f1a262b620f0c00b158e028401381e1046e08d45678ad715a20d241a5842d0a2e1dfc333878083c3002c56389f90142009c00c801f000a2a040488099159605146d48045159202dc05c871082fb36fc05ac2790379002e00580b515ca08fc567823916f502d629480b11592011405a80b313f22a040be81e103d6149456d41eb879237a20f0c17d01622b24294804513f218446f4417d81622b24005817d15a62b5c11a8ad1058a08dc56781810a52023c4fc80a1004e36e46d181e101f615242a5848306fa)) (q (ReplayFast.packedGroup 6 0x1cdc68e4aab8b0e07a4555470b8af219d206dc587175607a42e485c10e160b5406d860895571ffc3044aa98d9e3eda31cc5870c720552553c5eb098a183250dccf900e602542d4453d9dba13cc123853c8b0712b450d8b728afb17ac2be85828e7b30a439e4aa38aee358254ec2b70dae1f0a544c2a70d590e4e128856f0b0e286c2d48605072618e42ad4a878b16151a541cd270b720bd43bf84db030a2994540c23d0c1529966938a1b8b722e2a501c4c10a8d27e67058bf716ad27de1238bc68dc7393c37186f091e3178c5c547ff8e161ffc292485f8aca13cc260885f08b623c41ba499383b2151a478c0291e1918e62e08b8a84571cdc11544ff86360da427f8f950c71221e0128f9e800b07a479180049103172c3bc481b8a121732322c5cd0e6e1912405c0db0ab51ffe27b8d848ebf16443af413f951204fa3f6c35719451fa612e81d68fab2dcc00747cb96d607145b047c786ae30c23d5ca870c091e7e2548c1a8f3707145db4795853e172c22c47818aea0f923bfc06b01bd1dde630851918d11d8e7b2822a8eb3098412e89548e7331442fd8c5c8e6312c421547138bda1c4a393c63708b108d611a86748e272e2c00747118f3e24ec23289308e1f29cc0ed89e68e133d447ae4117822e046c08c8b58822f000408b8b0c8dd7013474246e38d0a080236fc055000104de09b800f02251b1e5328c4114851ade68e84288d63013c72c450389ca067c28146ad9b1a17da353caad053d134e00e84d28c23184469d46a58806115a0fdc1fb00011a8e3058b8d0c191a06122819d02110ec61d88c7d075519ee27685468cef139439846719df6171c5f746678c2e20c232bc15f021d192630b88908c6f17ac17e8555069518d627486d48c630f641ba438986d20e2230fc027002e034a308ca07174517c601b8c8687730e0c1dc87128bdf221440e80c11085178612e80e88b130a3422c457f8afe21b22c1c403098a33542f586a108ad0ebe1d7889c8afb15f439c457f855e20f22bec4410d4232ca2b4c58704bd155e2e285bf0b9605022aac4cd1b75044608884a48aa73d946b8454b82863eaa058c269016114ee2e98fb88a7315942c4453781163e4a298c3c1167114b61068680863b12bc18e452984a23a0a052c117014914962b287d489eb15c450d44d389522f0a263c5eb1e7513062b28edc897f025c7a244a181461c9a243c571049511f62b68ec888c312ac501445189de1f2a227c26709e910f61e78646886b1b8c50f43dd81262ac206dc49d01b50efe0198d868297052c76b43bb980a0d6c54e43b7963633b21d7c81b10e10dbe26284a919ca3ae45e143658d620d92149c47505262efa1a9c57107c90d462f0834109ca06d428f4325896e0d0411442ab8e860adc6c48441055609a460343038b161f0a062c4c9018909ee2b8825104f6286a17dc5e10682334a17cc4e50da90b9e2a2832a831306242858aa885cb030420a42e3898e19c2170c8f1110e21f216ec4af08450b6601a8fa485af13ac78e42c59f360f8a161c45901521e42155c5e71b120adc3a187c30a8637c414d829704ce252a14ec2311af90a562728ef285270fec5fe8423006a0cbc013830305fa114c22c816101ce32743ae422b8456183200cc56700310a46130870e850b0cdc22c428383421ba43458f4f0a010a062308eba84f706a40d685711bdd070e66e8c79038632b212bc44114a108ee79384fb1aca0054065423984ba1e6a11aceeb176908c62968e7884570bb41758b8d0c1508a62ee84350a3d0446085811102be127a111c07f1a65084640c8881018220fa0f5c09300e507861da84ab06fa0eb20eec5870f8506e61e6837482eb01e40418174836f15c426f406f805a01ba0c6c3e30699062e2a1847e8303067c78c417f8b0e19d20bec2ab1e62264a0aac569167503d60cf80f504ed04862f485e30a8d0426363850081f712bc75340b18fc6331c0588e2b053d03de1928c4881eb1e5428140e9833e0cca06fc577043d036e0af8fa28173057c08940b58b86172c14d40998ba21ffa044c25105d501ee2e785e71b123bd414d82eb190a10f4528404781822bac20a404588ca3aea01ec4b11ed900260788b7c800f0c440cb8dfc800b15ac0f485608007025c036400180022a0c000803d00f2001456b82251a1208cc5698adf15ca011405c817d15a900060038ad303922b3c0038ad30002000c5514007800200f403f80051ef638fa001c183007a01fc0dd87c70a5a002456d400181122b1c01e808115ae05440018ad3013a2b7c0008acf050607140038acc8003000c5698001008b00f407d809d15be307c0c685311b8d000e00081cd0392000c5668183159d000e01e807f039206e4567400195ae00f403d8003016a2b3c04c804700922b4456e818b00022b646b98acd1c12000c0238ad10316012456e803d00f635cc56680f51bad000601e800115a602741af8ade800302640228ac9000209e40448ac702a200f4001800506be36d456582e501b6377c32481150d4a048204cc27901122b1c0a8803d00fe18b46d9865b1b5a03a404c80df15a62b640e68acd0f8e0d4c56d40e981122b1c0a8803d0006001456f8db5013a2b2c5698d1b05ca0ebc5648abd02cd037e01e807b00f2000c540809915a6074456a828b05222a8c0c18aae813300f40448ac702a2) (ReplayFast.packedGroup 6 0x20720b7c45f02de346a6a9cd53027934166828c209aa701c403e8112892f101424b451b89ca146c65e85009aa33e3c10c4d49913e05944394d0586ae308a680c34d140e35ea0c9c34b0f92329c04781928b27164c30747dd8bd6164c3ee4a4194820c545154cfd862e0c6450e4cd187da024c1d64c758a26151a552caa508ad21de1ab8c74909321240da8876994700a452c4c279946309a5ccc61313512e5e3098948886f10dc013837a972b0d6c57c4b5596aa0d5c1af8d0496ab34041ac8cfc96a7100c74e4819836a20625a2caf906ae2bdc0008b5302322d12581cb03172e0d5c5cc462386be0d6466845bb8b76188c5ca4b5396a60d5c5aa453b89e614ea552c08d154934ee01383309a6715b428a4d1f896212cc195470594a61c1268ec56d09e2145268dc9cf1a3532d625783b299470d8c1b08ca29953323c1ac8c92994b0934644c1ef059d31ee63d81c50392317263dcc89039a311a632cc7b06b231da5d0cba1038a0d7c6394c3998c20d646324c27994a0d7c65a47478e8e309a5d4c35b17512f3e655835919691bde37b81c9163732941ab8caa83a301fc0458170839f07440e781cb18712c261ac8c448b4b169472747ed8fda0d7c1ac8c9e8fdb1fb465447998f320d7c1ab8bce876f0edc58d8b089a37227c233888e99e715cc31d4ac7886633ca53acce31c2e3b8a3a3c35f18411bf656389690eb91ade5fa8b4d064612bc2b98a751ce600bc35b8f8500da020404b837d1abd153637486fd0e8e3acc2a6423f847e182a637c4e918dd104e2d884129a1f15bc6878d13809e012c10e4d0f8ade17ac2638eeb06262af47a380909a1712ac3614d098ae2013c7e247d38aea1f4a67ace3d157a3c4c0484cef8b8a2a02676c3230f3d33a60cb8332881b10343a344618ae60c7c2304ce7833e3ba266fc2710b5e17da334c66900393376407886499b7364c73c85a899af03240638ac699a7364c0df8e79147933062748290993b067c0ce88f6870f133c1c340fd8c262632075c0eb01da02cc07e481783aa080a397c8171d2221b229ac5550a6913ae275872e977715bc5dd469b8ade1a6a31bc6370ee10c2e1eb830a982f12b460b45558bd6155218ec3ff063901ee15b807a852717941494c018566060224cc08b18010c2e185849880773d9401d455f9eca2b12088c09305e103560888377011a03542af410180fa0402107c20f19ad1fbe3f785cc935f26bc64e89b0935f11bc23489ae996711944c049bb8bb2176c4dd40bb8b8e17242e080bb02c21832656c4cf179927362ed85d71399327623289b88947041c64384a30b963b9a643c10709492dee2b88b7b0a512f662748bd8990b131c11a807d02da0ac2131cecd04c5255e2ed89569487290c5548a56983f175c60f4c79804e10143c84c69802e01b2614c6131195307e2ec85db137930763098a769837094456a4c0996f608625f4c0c117d1301e25f821e980b184c4c74bf78c26271a5f9c09304352f7615e8762979303c408f4bc78aee18ea567c15f159d2f0e04b821a977712bc7ab4bb78c2e27125dac0cf00012aa660480c115521a425d5c08b1e8127fe2ec85d70c2a27fa30ccd0f0c3218225d1c09500dd08de71582368d4f17b4353874294ff00ac5638a7e9737101c5964b8d8b1e1f0a361c4c50d8508de0dd8237043127862e884ed1249277e4ef846913c12cb62f98b2c96fb18fc00e4b7b9d8e086a3fbc329158d1cbe277861087d70fb41f58090835700a400b81aa816b02d40d8455f99760f5c088410182d612b4080872e85c7100c17141938326157a088c3fd0952044405584a4894f1fdc35084a696d7184c38447698fc6041c3b44b638ba61732131c26314812d86016821e95eb086457a821a96772f742124b398e860f7c3e142c7858e372a59bc2650fc6294414f4b3587be118a599c9690b992cae03584b30275165e2cb84de961b2e2c3068ad31a6e057c6fb8f58825f0fe40974afb8436350c57ac02f03592bce1328ee695d73a7c14f4ae38bda1d0c57187c295cb161c2b2817f171638dc2e285c110160b4234dc2551afd141627386990d361ae432987010a0a382c1c2855095c73ca466349f78aca161c2f484f313ee1302570c25b03ad1f561a985d309621f52163c0f3058d2b7e37386fb1f5d15f6262857c824712c40b6816b15be048c74b82d105a61714358860a95bf2ff421285c315a513360b6816b1a6e1ac408282d2870f1334048413f827e0e1c1c18381165d0e1e6738387166504fe59a8cf5070a33a209ec13f02792b763068f630c152b6e214873107f611fa07fcf650cf205ac6fb80fe95b313243074ad59eca3cdc11a8f6505de3cdc56a816b0d7e2b5e560860a95ab3d941778f3702d62b045698f890c1e17041e885391e992b4e7a1860c95a339243054acf893604341368f3e959b0254039468180aa1a0239bc19d0cdf2d04122866e8d6f1cdc35b46b18e6e1ac2375c7370dd51d8e39b8762877f1cdc1df46a38e6e1a8a565c7371ad908d639b823495931cdc6d849138e6e244a231c73708c52b1e39b8bc88c431cdc3104ac58e6e3dda124c73704912b0639b8bb484d71cdc1354a378e6e28da4b4c73712d119e639b867885631cdc1584abd8e6e2eea55dc737166d2a6e39b8a9a956b1cdc70f4ab38e6e35aa048c737012100ae39b802a955f))))) (q (q (q (ReplayFast.packedGroup 6 0x8162e8800d03321e8c2b68aed001e01dc29f820505ca0a1c2fa8f75046a095479b42878bb617dc1ae871b0c2624c44a3893f050e2452172c00d033208145cb8bcb06b906662b685d1003206645768db0850f0fd46604205801a3ce42fa897f001a15b42e88aed0bb617dc38d86c90c2625ec4b9831514f9066627680190ace1744576858714b2156c5c88c2d0b2500360cc8dc700190666156800d801a081460e87a303320e34102800d05ca14fc4da828711c6238445781b509d21a3c37c835b0a3d0a1e006820505ca0a1c2398a1c850f003417282870bea1f3451f868f0d7a0e2a1c6c2e5001a1e8c2fa801908d613b42b685870ab63dd46168d9e86df06d458842e58f460b940ccc53f001a289412881bd03310b96143853f001a08144da85f70e361a2c51f861312610a1e0068e81040b0814006828714290816006853f144a06f43d185f5040a0b92192c0c106dd0b9619282870a7e0b941b780c1062a231a1b7c5ad1d3617da172c2e50e3617dc2d785d717d22332172c68b0d920b94207848d11590c967c08287801a0dbc2ed8f7f0bee1c6c364828700320c446ad8c410c2626042b48986850f176c006853f06de3dfc2fb87210df21c6c3648841050e230446188b909d21b547c883151aba0c92143c7a3001a14fc512836f1efe15b414382510a7e06f41c64287908230142ed85f70e321a5439086f90e361b2435481b509d21b542bc828706221454331c5c10c150fde3098960850f15e46ad867511fa356c20789710f1a16d41fb8fb105120a1c6f081511b5a351a235c25109ea12fc676436f801a14fc51281bd0f4611c41b78251071b1ec469e8c7a86df0d742ed85f70e361a2c72f8cf4864b15e445e825f117d0036518800c85f70af417841998bea0662006c5f50f460034114c5291d2608161288199857a1ec2006ca31064a09043d1800d0c2614fc12a8199045208143be846b046a24ea114c6131a2a1e8411a4205833628fc347866d0ca6267410281b51d4a015451641998c263dac3c98234801b0dbc00680bf8c262422006c36f05f60c943d185db04b617dc38d87210e321a2c37c86d30c263ba4458877d0ef6066405f853f04aa251c11a81b5001a08a449d436f85f60c94120819b06ba184c4d488cb0a7e01541c6893504090d762ed8725147d0cf62c38cd885f70c9430987a30f2625542ed85f70e421c6429f82550df21b4c11a898f130206d417d8229868215e43318228864b28c43098829067a0c9429f861308d60dbc4d48a2d144228fc1ae868f145e1be4385863486df0c94235833d033614fc309845f0ba219fc68a83fb098e17ac1ae8d3f1392297c1b789c106d23944621467f88be28fc34786bd0716239c1ae88ef06de0d841b18ef911d10e2e1b083631f610cf6192845f0a7e15b42e889df1b763dac6eb83fb0c26255446084c70bd606d402a8d3f067a1aec372835d1082297c1b78635130e15e41b48a1b16390d762b680190b0e2f842b48a34867b015422f833d10820dbc4c3836906b90c9629f838b0a42184c45889090ef6251c1c6825b036a17dc38d87210e321a2c37c86d3017e3ba40cc800d0af219d43078325127514863098900871714fc1c5819b0c260e3435685f70e3619fc3458a3f1e6a26a4465899904b2015440b82ce871b175c2ed89c6871714fc2b6861312aa23044b9898f0bb601540da85f70e361c8435486f9067a210431a84e90af2147c2d4834107c226041c5825f06d2261a19ec01919da0c446df400d836a1c6434a87210df2148417d833d00190d761ae838c9baf11cc4804dc7856620ba6e0c575043d035679380d49b7f0f847d8435d86ba0e2a6ddc47312e5277e239898e9193101c3f748bb8b0e22ec17f8be08fdf17ac3f748bb8b0e277c5f048af917622bc51f88c89b63161c6d8406f9aa201bc03f81f495d72bac16846a18d420a7a6dcce2b059d36d677f85a89b632f842b38a590b523bfc3e24a598b3634ac5f04a3994b228e221ac153086936a651281f29b47166c1dd4d9b910e363a6c6c7b91c81029e053829e9b0f142c3ae4d538b3a354a6bfc4ab1c6935ee25a8b429ae701f47ad4d71912e0da443c4d6d89763a7c22b4ad987a60f4430745999566166456c4d538b36027c560453d8b0e17a429e4d37895638b256fcadf1c9d2aae0f48d6d155533d630988b0926b3c442fb463d9a8618f2499cd9305dd083e017820e925f15c467a42918e160be206cc933125e24d406c829099db15947194c678bbe06d46338b4091bb388454042498aee092468380651bf62a0246dcd530c09215e42b88db07f22372234c46910b1307630989b091cb184c516485787ea0fcc472446988d2215a35bcced0d6d2eb67588a449463184c5184b478bee1c6c374819d1682393c60e418f837a3a4c0c78524945307441774875913a393c37386fb10b220a443a8e61112127ee69b860c827b04f45d68a288c47188c4fd451b8682146a57bc5ed05362ab4306423f95ee2d1c00041c1847e07026b6c5c10a492e765ce860c8893349430540a788921832036c0a7021d000e739802d000601b41d580811d512d7e0fd8b5e9ad7181c6c2855a8b270dd476a85929aa7124c30449df9b0a183a237c9df08ca11bc4f14bad8062354a2bec4a90af90a4627282908f8f2eb41af87c69ab3023c0e04d499a92) (q (ReplayFast.packedGroup 6 0x36e06d84d304c2036c08481970712096c15381d711ca123c3098333145d123e53784c10b0a06a42968b9104f6005c0dc825f096d0e2606d8b9884c3036c309897281b71e8c5188599021209840d481970c260e240db80db0a0a07644e340db8bea145c0eb8cc50b6a096c3f986e713821af406d8d79091e0da436943898c2614142fa89b112460c92130c109032e184c4aa81a90cea06dc4c38679131e162c2f485950ec22e4413083e10712210233cc5db09ca33140da86e70dda1bcc390851f06b617da33ac9550bb617d44bd897f0e7918062bc85a48b33160c30085830212065c614825b0b320ccc30988ee8b3304240cb85830b3230a412d81d70ba6184c47685650b0e1d842f485950982236c13045998b321806153880c8b3330a42ed861311be11c439e45058a0a3ba22c1c613118101be037824a8a4332cc4bd45058d1e1bb418b8506896f15945378e930a7904263d18109001a1b14022410982120c0c25b4109808a0a840448045001a12dc15987c30af2184c3848505131e24044b988c10dce175c27280550de6365408445058e123314159898e899b20fc5a0881e896f28c402240ff8b1a03fa24bc4e518cd11a62e78496832306446774465854a339a218c02717350fde2e98f608617171c185435d87be1332130c58510bd03fe2c380fe825f163433c410384a22dea080c1a10a090116022810316722e340808df702d624ba080c00d008a040c59c87c303ba03fc2bc83031a4a04041bc812f04c219e40b58d6684c309840cf86a90c261d5412e87ac84c31db44208765086104be00682608203040425686791cb61f6a081c5f50206041e128870c8207011408185870b160d7409783f7001e11a408343f78b0e11921aec1030b0e0034022800f0b1e07c42c683f7025f161c00780770b1a17d4080812f1581040e006804506ba040a234c00f033e184c43a4465801e01042fa82bd19090fde1bc82618c261c244a28a2b14c629cc3878e64825f2acc0b682fa820f307c7c085210c2625844c78759020d040e00780410bea1c340ec860b0cea183c12085b90baa12dc2348103025e067c30987f30eaa1192097c84109ce0fdc47a88f311f223f447f8261025d0fde0ce86e307ed11a608084ad0b310d7602285f50aca160c386860b1c6e2b942e08d6b19461ffa114c4710649011602284f504521d0c59c8b8d06ba37da114c5f50452011207ec1e31bee3cac55d858d15b22e42022c0fd008a18040ee83030e8612dc3e185790dca067c309870b0eaa16cc2da825d13b627a4234848913c91d567d381d714ed11a6143830303ba278c2ec8469168d1c2e48a87e9128d1b964208521033a2b7c30981db12c1180618181dd0e861f0c2f68e43198e09943f18af3016236e45608f291cc604343b486010d851aa635483330b4a097448746a9922e1fa44a6443195be16940ed895d06d2257a022c0fd008a10c40cf86130fe60ccc0eb82710d1e1bb4329850109c61aa40ec86d3145a23b4292805503aa382a354c4650dca251a218c0fd008a1484309896112aa1d642ed810703b2263a083c4e5168206d463386e70d2a1bcc30e8289052210c44c04045808a2b947ac80f103b217d435e8c1f033e184c23282830e3617dc35481070da6393c76786e7143227046bc8d2113511b4e4e48ae114ed1aa65d68ecf135d11964848ecf1291011657285f510823d6407886bd008a041c29087550dce184c6bc8973130239544c340458a421d5437786130d9e25cc4c0804512f50dbe13084e507e503f6006836f0d52077407e8613128a1c2451588eb13ce11944cb46a98e861f0c2f685f5198e09943f18f290ba621fc0678767151611ec2208f05053d0dbe00686d3001a0dbc30989450e1228ac47586a908cb1c3c232436f801a161c2b28a1b0c2625143848a2b11d601541b786e582fe27da1b7c9c5031e0dbc53846d38bea2b940ec8f59139a1af408181070da5040e4e680fd0c2629cc4e28a7114c62954354825b09d2040a083c5d31eca041c25485990e191b4e13185f70e361a2c30986a88d7b17ac5ee446580aa1a0a1f9c46507e62e9235dc5f50a8d1aa6384898d1dd2271233fc5a307c919b667e8a408b5f009408645939f361e0a2becd730d61159e4ff85f6825f0da4097400d801a1e8a037c02d00dd134e3098f98891b15f426284d2855b277400c89e1071905be23f872c818f171c66b8ede801b00342fa82ad08be123454c8b29139e12c40b78bfd018e0e32246c53f001a1f0c156845f0bea2a6459489cf08d6300c79387c91b4511ae1fd8321165a0e3619483210df90ab600682ad071716743e142ad8a7e0ab206ac0d50f3d0d760ad8aba855b0bac00682ad16721d0c2f68b8d0ada174426f82ef13f60fec76d8c7b06ba11046278d3285cb0fec5fe8b3b05c90d7620e8b42862b2b8c3f142e59e4e2cb4065429985322ab414b42ad8bea00342408a25171a06ec63d4287898a1d0a102c5ed045500360068dc7055a00320ccc2ed0ec6049c75e400d801a3ce400681990f4617442b68a2515da081412882e50a5108160cc82050ba200342b68aed144e289400781f30c2625544e489a913822424733899883330a1c00684ad01320664006428791760062102c00d1e7200345128205050e1e8c12885290fa60b9629b8ad503e90a1e00c87d31175) (ReplayFast.packedGroup 6 0x1eb65d48bce8f43120454c8b8e8f372b2c0b680908f2b079c00747938ba229fa149c4b105250a8e0da82a3147e09146e74205856e08123b7c1db0ede372a31fc2651b722cda249cc6506c63c021ecc82f05530aa441843d798ae0d6c62e42ff810a0b041db41a3834a068c015416f91960154484413185fe0cf41ec85131716178c71b83d70bda17140988ced02de0aec34f864715ca37dc6ff416f99da2e2c2f1833d03b217b407c8e3702fe05bc1758f7882df294c268816f08ee3dd46664131840e38346a08131187a0b421ecc2ff09da2e2c2f1833d03b217b471b83d702fe3a3c028856d0a2a1f1426583d91566169c7bc82bb08fe2ef21eccb8b0bc607642f680f9061b073c38682ba85ff18fc17f830d07b23bb42498b4287b315b428a879303461d0c307801d0b360f6411e859d06f21f4c2b685450f2a3de415d877b076d1e5631c8df68c7f18fc1bb47939b2e297c31fc63f1cd11e360498ec68ef714fc653476d80920f046d947698be61e523b2cc9d12d6066c48f41cf839e1ec209ec0370062092a00dc4b118d6006c398840102791d561a981a887133e841c441f1801e07c22feca6d036a270a098c7550b0e17f42568b430bfa04c43aa8565030a32fc019802f182e07b47068a3c8bfb1d5409881a917c217f43074755801e293a3a9c1a104ba139c0788ae905963c6c34c444d905a076c430417b82f6087a223c44d088e350a3a8c8871a8510be2178745039a07243a9473d82b639da217c745085e1e6c5d8471183ca0872387c59f1af91c2e30487079ae6253a372c8191019085e7498d93042d1b8e0098d3a8dbf151415f469f80fe1a7a369caaf084d045e08b835915f10d5e5988357165d1aa66718e170c111a6e1348d6e8cf32fd400643c7932a20b21b2cc8f078e325a042c365010a2bbc3ad40858a8a02143a883648ceb2d6c1a78e171b69045e08b8be3022e2bf45a544b7929635f2176c4b705d9199e2ba84f10346145231dcf270fa118e65f98c088c5f12ac55142b58bda174428482b48c03173c6934489897212222fecc2d1b0901ce4168879019e17bc03986df10391306159883a86cb13041b245e7805e3bc22bfc5d90bae295a266c0370055055627681548983130426640c78fee031a266c0850a8a15fa20cc1bb110e06c220ac31f064e25a215ac32908320c845994085810a0ad43ad8414896f383c1754415810a0d962608a0e8397058c772408589fa072c7d080850042150c0dd838b039d0a5e0cf88fa83ff20e41578868839713040e5829703fe15c433382a10bce150c2fe845f055e219443783190a061bbc36784151882203c6e18868852f173c1508bbf040a07fc2a18297106e07fc41f83651a5220ca14bc2a10a862efc2e782af052d07ee032809e833b067c0ce88fe839707ec54e85e7054207fc2fe845f0a86072c23c86171062219425b83190dde3b0c3678cdd188221a46ab856904be0d9c300887083970a842a181ff0b9e2efc14b82af106e20fc26685dd09ca0d0437386f30396147a14bc86710de0d94694886283ff21ac157883a83f72a7427e8c9d0c2e1c2205ac5e70b9e02d414b4001800207ec0ff8b788c3b1c1c3024599833a067c40f4585804a099c57b407b84ca01ec3f145839e4e0c722a0cb3909a21d0a28dc1a10a3514f63748cc486cb0c5c1b286768a5b374419784268a4b2aec10d452189ee1842282cc6d06b231c2280ce211aa10ad657782b509830a8410244b790422d04437448f83520422080c1db02020b2a238cd8b17c911be18c831713d510363d18249946217d4083824887e71504061860d166a182a124c0bf049212cc2fa84fd03520af41f9860516d62a521f9c56f04910e261df836f80523aaa124c5f509fa041c06dc1a9008902fe51880bf0f45036627e86ba817f02fc06680da817f036405f836f0712092430989b101fa096c67442499d9e09221c4c36f017e03647c085db01fa065c72786ed0e423dfc2fb40fd8a5203f427a436f81b20dbc1c48c1d04b6184c7d38930871309241f983888493139c1248c2886df02fc06c85f51f02176c309836f0d7a14821b7c4fd0bee1c6c37487091c9d02fe06c80bf1d9e0dba1f9c25b0bb6139c72f83250d1e1a24376840d0c390dbe05f80d91852307427382498182300205fc0bf01b6036427385491f02176c309879312f625843ac83f30492260205fc0d906de11bc76780be88df3e9c30987f2871330a412d8fa719e90dbe06c804109ce036c27e8f810bb6184c480897b12c2076c3ac83f3130208d434d85790e122b7a06cc0db01b215dc31d80d901b60e241b7861303b2291447786d3064a065c6878bac849308d426385eb00fa09221c4c0d910820dbe1c980da81b3036c06680d883af22cc192893681b303640eb8ae5172e068430981d90da5075e572884081b30e241b780d90c2608a452240d98082036c27e84710bb6123c0eb85870d3608d44fb8711064a17dc48880d90e35075e12d85db008215bc1418ead0342184c38d868f03ae17dc376850109c6161c292869b0c5e08d429e8a4308dd123e31c80da88e3010406d85870d3608d44d7832518390dbe02080db10823e042ed85870d3608d44fb861312f625844c0836f131d0e262c18c290bb6184c46f88b111a2068423886ac800b0dcc00240db89fa036a130c0270219))) (q (q (ReplayFast.packedGroup 6 0x324402d83c3029201241218c8f029e0d041238dcd0dc2166c2c08c98829f02945f682470086324402d83c3029201240a7424782ba08860268057044202441e98c99044e0d52121c445196d02960568b6d028e010c648805b078605240248485014a369c32686330cb6059e0b3824306a9062e65b8c8e828f02b45b68115023a12fc58c405b808632440c58147078a326402d8c94828f062c64a814700b632620a3c0ad16da0e5458c811d048e32346458233028e062c64a8c9700863244024835b1b66323c250865d17710e561238c8d0316325402b836306b6324c647836b87423692123c18b042b0d8464a418b992e062c6548c9703160cfc0a1cc97024b0f4402b83ef073e085208cc0ad16da047408c40598a8611da021c0591632010c60a80ad16da047408c83bd0286133202cc36b099a0162021c043163201641e683950c8d016664981250289010e123842d00860ef40568b6d00ae016408d8bed07920f54182843f088a1bac64b8bb90442028c0a98dab07962fe464c43c9824a0cfa02cc125067e046412383bd087a10fc1bf8c9700b2190406e4247824a091c19f436b873a0e6c1b543bd86ce325464883c900ae0f341f78aa117250ece1e783de87330e7c1f7411982320b661e48c948317076467f411999260d7c6468ca9023237b46488c971b42189c6d680dd03161dc206ec0ad16da10b422280dd1771049608c812519260e44266412587c232a208cc3b3192e04641ea824700ae0e6422d8483024a0fbc6494125885a02b45b6805707c20ef416c8bb9086a13641f3841f182a2c640928ab08733091c21683d506fe0e441cc8c9316320ef420f82d91771107e02180ad16da015c05181531b56287c11086430dd6189416d8c1482330ecc123842d015a2db45f6841f06fe0e441cc82d916322ee408d811900b1107e653845b197614fc19543b380ae3c2c64a836319260e444a7436580ae36944a78cb0828702b45b68395083e2c6431386290c4a010c6d6866102862fb41b287e1156e2ee4216824e828702b45b6811d028637642a54365815a2db41b2815f093a39ac2168441049e2ee21b2cc8f015a2db402b8c9706ca05241d98de9143e08845dc815d1591107e0568b6d06fe0e5416d8b1887bf0d6c64743b3885a10cc5288bb8865b0dfc1c1832d00622c621aac5a719050b6664983631952111464a41639932089c641414b84420242095c3df01210466320814a815b046460a8057015a3234550835f067e324c2d085a70c3a369208cc11905b2033a08cc0ad191a0bcc0b18119026a085208cc12b015a046402b8e57067e150c6d28ca709660eca095caa10256367208cc11905b2120208ccc9505b22a6471d8c9505b20b82056c0ad06a902be2a385a7023102b605682d9154202bc05486e3083e12f427587ee897b107c16c86e309022a842f284438a121fea20fc2d9015a323c1ad8479192902b61aa82d9006a2fec28480af015a0bf455087fb0a5e3a741a6435581a20b661aa8c9305b2107c64682f306ab015c22184bd191a36941f7894f07a60d54263852b9dc611fa1aacc8f06aa3252266c057079a0fba25ec4210429111e2d381ce888712bc10a443b890212c456d43a9819e032c0578422842b2a846ce4213954218140188057042a0ea410981ce87930d8c649436b9542181208cc513039d015e02b8c9302320b661b18c948233046402b808105b214ac43142d98232020416c836b191a34b4297860886d7015c179c35f19250b6602b8c93023237b40a2c35f1919046602b8ca880b70d841ad8c8d0016323a02bc0570b36326202bc05b067e046464a8057192e016c646809d1906089c04b8b19010201f421f8cff069239ac123851705e6120c64883c5070a0dac050ce030d69015e04e8c83044e025c58c8043013630541e581491bd218b4312865b01422db408e8057048a059a050c09b182a052404b8b1900860f2c04e8c83044e046464a805b191a0cfc0e78079154200cc0a28bb9079210b421d8443186e350c050802b060a0b621e4c64f048e0b66648872b03ee365a0a2c08100fa1114700411980b60d84646405b8232323c02d835b1929016e08c8c8f079202746418227012e2c64021809b182a05146f48625039e00dc28982d9035607dc02d805706fe2db420f87f6828b026c60a81490286051464b8bed04ae2ee216cc32f05b20dfc16d8b6c823302746418227012e2c64021809b182a020403c8aa105fa32dc6a6842d023237b4222843b192e2ee41e58c37039e02846a184cc823332dc216808105fa3534697809d1906089c04b8b190086026c60a8aa1023219745dc8447078a32441c88d2b0fb6120c5f686510a7e3c7c5b64447885a0bf403c8c37039e028422384cc8233026c60a8c95085a02746418227012e2c64021807d192e13541e581491aaa12f408a8119090635b45f64863992632a41af8d2d1919217e1f58bfe8d8b021412486c4848309047be4821857a0bb2209c6cf082520660d48a9082f3024c0bc41619cf62e340c88b390e862a04224829f02c206146fb8abb09e9205e0078df7024e2d22407c2870219203667d8ac717891ffe2298455080e381a3fbc51306551fce46780c1136d10be2178c7a8fb712746c2448987f21222000c00116bd18ae00a862a8f631ec41ac835b18691ec661883631865) (ReplayFast.packedGroup 6 0x216217ac2f50a86217217ac2f510b61cec022819f198a1bc43498465040a211217ac2f30a8a2182179c61310b10b8e06080f5833e09dc07a84130d210b6e01a8f270196110c78f41af860606ba16ccae5001d05760ae8b7c85af15ac38842179a1a085a16ac4f30a410b362698ebe836706cc5d042c7959e195a15bc0c107ea394c16342a98b361c2a094c2e317a2130c082812908c50a4615b8bbe84eb1f944e541078a8a041a127c22910f9091e20e832a8467174418a82bc82fb0214124817c83b70684273825d03b637246c186db0d1e1a2432987010d2e382c2a785511bb6046c1c28233078a05346db4243810a36643b7422d89360b32113c43b02e508867a586d4842b0c5c0cf8bb308c9084e0cf853c8107020c2a08076835f17b431f8056833313a40c5c8790a92225c0a983f9091234642bc86d91f6a1f0c429416384ee09d4042825b10a505865f7800c82bb0014334411984fe3c7a06ecf3901b9006e007801a81bb174c59f845f0856108c1d485c70ada1dd2022c0dd008a20f206ec83b0a8a39d203dcea30ced011606e84fd023220cc41e837f02c201ec42181470492011466387c303ba065c0ea857915be210203dc161107a01ec0ae882e82c320f40b08163032e007418b84f50a8620ec029883f02d30f9c1c787230ced059e39f884082c720f418b85070dce1bcc0b08163105e059c1a88291106d059e2a1883e82c71cd41024161907a0dfc42181470492011402b81a882bb0c5c6be857902ba162c41f415d85f232f459341598a7e389c512894a82a735c445540c384ca2baa02fc4e914f1013e43c8ce11039010e2e882d6800b12ac5a18004803b166402140058ade3adc0278373003a00147ac401d893a0072027c56f09561814027856f095616f42df85b9190e017c0618bfe80bf16f42558c870b7216fc027805f0187030c1f5405f8b7a1de400284ab0b9e15bc1d883ab00fe017c50185d31e9207ba002c56f095600140a984a31686181468482f502b2087c10c806503c61ac41f585a882b3054c2b784ab0c0a2d0c68484a31d42078c106885e82a700142b784ab093a3a52002c005095615bc744849e800b001400e414f91020b52075ce7d1ece03aa0a5c5d103321eba0a4c5ef176901660428058828f02145188843054a214a0a2c74b001904a60f182d2824b00b405581290195046608c85ed171621040928545107a3a9c25784ab106a20e44b2883a8287166c3e141259f06210a08cc119024a1c344b78125905e15bc2a1883f0bbe151441e81b509ca35f42bc859b0b0e147442086f50dd215343a484af106904662ce8d7d071620bc08c8843081a20f429f8d93057a20fc0da800a8233021441782a9010a20bc08c85430a8a20fc41e8f7d049a09440df881f0b3206a424b81b50b4e2c2208cc0851462210a06ec831015b185c41d40a58a8a1d9a050c61710f9016e010804f002201440d7856b0ac1016642383d880af09442b88b390e8617b45c681dd1bee056c0b0852480930d841b18c551a5e316a021c82b033620f2005c0a10086324402480ad16da002c6468057085a016464b83c306c20d7c64a8c93088a2ee4051811880b3015c0058c8d014210fc10a4057814a324c050805706920c1c1a7800b191a016c60a80ad06c2325421e8c4900b10296005814480af002c64680a1079e0bca005c0a105fa002c21683490ee202841ed8760801702840218c910092002c64c80571926029406e805705b103766f68445192e2ee406e81531b5a351c64540a580ae324c050800b05fa0d241ed83630a56325202bc0a100ae36940508cb7079e016c60a80ad06fe04945dc8243014a17c4223412580ae02841b58b19079e010c648800b19320f140a180ad16da054c20f8a1f17da190c08d8f3c814b2e7c32340a199522a8419f8b4f014232a419f85a10b4e0f943fb81ce8143016c60a80a102b2015c0b840a181420cfc0568b6d014a2ee405180431922323c17b83c1009232a42cd8c99024a325c0a98c2b0c86192c35986af06da0d142bd8daa814302945dc80431922323c1e0805b182a10b42198c9719520d0469c84830b36051c29880a1193102965dc80a519260dfc64780ad16da028c0218c910782012402b894f06ca325c08cc153028e36aa052c37f0086324402d8c1507060e0458c8c8d07ba04cc109405b829e029464981191632052c646805700b60dfc558803100e2010c64882fd065a1e04197405b80b6029464984d9008632441e1814900920d0c05281191632052c646805b192613640218c91078605240a7800b1932089c1168c8318fe320408a83e9091605a20a7c0a51951052e17980a5814a32340218c91015a2db40a58b19070a0b6c312814e8297029419f814b028e010c648805b078605240248057154205746d780dc82bb193c00b83a5195e36920a7c1470086324402d83c3029201246f4414b814a085464641478b4e166c0b140a580b605240568b6d028e02945dc814b049e36b432f816700b602945dc814b015a2db4051804319220f0c0a480491b55052e2168433031502960a380431922016c1e1814900922a840528bed009a05740a58c950486053c647848305ee3a7c1108d550eda12e435583450a2e02bc6ce85451a3d052e0218c9100b60f0c0a4804900ae13541d9814b1aa9053e0528bed0086)) (q (ReplayFast.packedGroup 6 0x2a6054801b085a12a46b98d3101672bc417740a98b9e186c00d842d01520ff45d583ff1b1202cc6de80c0816702a41ff840101ba3e5c05940dd803610b46f18d89193610ba060c01b085a362464d8de3053a10ba059c1a91bf2144c21540a9884a108c05285cf0bc60b6a052c04501523ea405280cd003610b46c482e11b222bc42a180b316d23e1c1088341036a31dc1a78c468167066c40281cd170d02a63178fa9003610b473b8d731a6237da052c0cd1f52033a04bc5430379024e5608d7c8077299c177401b8a86006c6c480c1007602f41b98093012e029460182111f0e06d461380f306d50296289803704f606a204bc093017a00bc04b851306de352a04bc093029e0dcc05e8d89180608447c381b5184e025c76383a31ac1024e0528251012602cc0bc82ee812702942f280b3017a02a4108804501261bd410987670aea13ac04c851505de0e9c1ee40938bca02f405482111b12011442585df036a0bbc2f280b3017a02a410880930a8a072c1978766814b02cc05e8d89014a300c5cf84d6816734d40598d89023d02ce27a80bd0bca362405980a9014b201402280a50d1e28fc42540b39b1204746c485e506e60374073866501660b42073cb9d004a009c0f6808f18f60d2c1ad874481bb179469a82a11b12037433282d301f20bd408e80bd0bca046440280e7008904662038027002606cc60140f98b9602cc7cd811b0f21037605e85e51a6a0a840548805008a039c17a82cf04b2037479a40e7932e037634780a58dda0292054c3fb0e4e300a052c2111682029201dcd89053a03042f2801b1b12173c054803b01ba064c0a780f90f22116405980e681f337542f285cf0b96101c1fd81191b12358408e8d890bca03e422a8fbd1605064e06e8d890bca03e419f809504a2169c63e83ba81bb362469a80dd023f0b2417340dd9b12179407c85cf067e03740e5811f08aa114c2e58192823f17946c480f9042e144c1398d410f22126c08f42738bca142c6c48c790b9e2c1446481a2842f37dc0d441cb8bca362469887fe829f14440a7411f823e1b920c9c5cf0bca36240738407023b381c17740e7823a1e4206ec0f9067e01f406e80e7080e02cc08ecddd1b15037603e833f08b2172c20183fb0976046406e86e48233144c6fa40dd9606026c5a2403b8182179400d8d8900763c9c067834b140e0fec552403b8182179406e844b1b1200ec08e8027023104766c48e071bed00ee08e8665194e173c01d80e71c0e022c046834b06120b1417785530b3a384201dc5cf004a009c6a080b3067e17342a285a30076064c27d411d8026005c08dc99101cd037600d8637194e02a469a82a11b12011437280dd05d20cfc0cb82770d2219640e5811b01e7077c2a2836e81bb34d40228d89003602a437280c10c6e179415085cf01ba04740118405068e0f8c22b825904e61a4432c821700a62f2407982ee842f3624372811f02be2b2a08fc23f06c22bfa08ec5cf1b1234d415085e50c6e1b9406e834b140e340404684570d4a12ec16840dd994e037402982c503be046e2dd83ad109103ce04a82d105a634041048c6881bb011417a8dcb0d2219641628a070d4a047c0798895036a213a054c0c10bca006c2e780dd023634bc17e811d01522f6a08ecb7706c62dd208dc5e51b1203e408d8b7681bb006c06e836a81f30b0c06740dd984e077c7938b6f06c22dda060cd89111621340da829d01821dc41b640c19b12213444581b5053a0dac69a82a1008a006c6c4884d01821e2c34786ed111606d4188850311120a7469a80f901ba046e1ad8b7081bb033c21080dc81f3173c5bb80cf0bf20c8c16d40c19116362442681b50036204c02280bd018221ec1c7838305120e2c25f80f9163e047408d8c1917e2055c14240f981f234346c9821714d620921c7c34d0ee21f42144c01b102602f402280c110f631ac4458d89109a06d41c182891a7239da1c1cd89053a1eb2144c813017a0114060887b1b120e0c14484bf07170dac583869f037d0e0e40980bd008a030443d828506ff057c73b4289817a2e52142cc6b021a12ec00980270a8a14b20d9cb630a1214b200dcd890036150c0d98983137a3ea45118545042a297206bc25b0bbe1a543798eef0512147c1f880d705090b267b282c8803706cc00d42e784aa08d20d9cd891a6a06cc1648af105de05b411a41b398360b6208ccbf903be2e4200dc5170706006c1c180171b12145c01481bd0046385c3b88b5b0c422e44613854505c206a40d9401b9a6a36247d485cf05ce2dcc5a18f9706fe0cac00d85f9001e0462173cd89005206f425882e105ce0e161dd85450b4e0dbc63d43838a2e3ea41a68383095a151469a85171f520d341c184b105c2173c68f83bb0bf2169c34f84190ded0e0e2e78b7316863e5c1bf832b1e3e006a1bfcd9d077502a605486110ff50dce6c4829c86db2d6c61342a5836a0a94005436b96360d841ad8c9e869f0d341a780291ab10d966c982ea86ab10b4686834d04a21bda1a8c6ed0a050d2672187a6868b11cc79043438bda1f8c663874302be15f430540038b06000a19fc7cb039a07245ae43378bf6002a197c33710450b0e1fd82c2865b15545c0414f8ae206a2082c105029d0c1e0108011034d0be67b8837685ef131c7758b8d01210bd617a82f310c10bd617a88550c2e) (ReplayFast.packedGroup 6 0xf940b94035978e099c132802f006a15c41f281d10aae06b46a8403984ce099401785f307f6174c1f28af503a2050201ac035178e09a413285c9005e15d43c0838d0a2a1e3404482e903a203aa01ac78f02ee05d2017c035015609a42b5802f07ca032a01ac02f0ad6174c01a8033005a00e4257817b076900e601780ab006615ac2e4802d01a6087c01c8475177e0a34145876908b616742ad4039805e00cc0648109010a00d42b5802d043e13d416081731a92169c3a3402f8ad6137c01c856b015617241fd802f01ee116c2ad801717f100e6055802f0b923a1c1fd80f7002e15ac07680d301a200e41038a030a720dd201cc56b01561724017801707f603dc06980d103ca03b405c8011021200e402e8031041203842ad898b0be602141db828d08ba025c3e382ef1a9103860428d8503722f5c14683b681a315743188560807300bc055856b05ae087c0688039002217cc04283fb083a1a7422c80e5051a2ad45de40d38ad6137a05cc56b07c900be2b583e5005d016e134826501722004089402f8156099c134856b005e344c015805b05fa03b42e48a370ab60c7408480e102e6352406940ed8be60fec23a8589177d0386055826704d200bc02d8a37055a0a4450140d38ad6034c2cf8c0681a7174c6b4841d0f61016e05582670ad600bc68982ad0da611d44c9402f8156172401789dd00b500be05580d3005e099c0d640d38156099c134838d035903462e98334815702ac23a80d0815702ac3ae84f709da13e42b58c0301a6038c0728f731a2600ac018821f0fba2af2069c2d50eb9034629d867b0eb902ae3ae853b015611d433d40ab81c217cc3ae84f909ee034c06880ab017a13b4271853b0ad602141fd81f70ba60e2411b8d130c8a00d401680c9043a05cc35085590b4e03b43978181008903b607681c5184d03b65ea8c0f160230446058c13029a08bc1dc40e7821205cc1608d490016071460640d187f6174c394864501920342070c0d30be61d74276856b07f6174c1c48d130c8a00b427a40d38eba13b427c853b0ad617cc071829f1dc208da055c56b07f6174c7a98beb03d202ac09283bf043903462b587291e4e0efc5b080ca818317bc5a840a79076372442c40a3898a129c65c4001850e17b400080278b36182a000c02f0002030429f8eeb171a131c2898027013224bc25a82b508d5009e00080c1005e144c00682f70ada174405185a90a8a1424492838d02b2009c79b80d10bde0cfa013c5d1005e142449280c1071a1514013808509020b045de40a38002030401780a305ee3bac2f685d10d4602542848925071a35ec06881368147131c2b487c518b100be3e1859d004e000409880ed0e8613143e180c10286039c0698eeb0ba2142c49280a7005e00cc6a98d7b085a09e460181731be20b7c3118b550f322c0c11280a302a20382073c5450182009c2638b8d02863bac0738085076d03b6277830e81cf1e6c16040d38286009c2f6856d0a2a17245c6853f01521d0c14f8441077502a60dd8e1d1a3900a674585ed1b82199c0d28a8104ca1d0c3f18793053e095c218402781820bdc29f856d098e17b42e8863706961dec014801709de0f8c28a8265034e009c2cd80a90ab60642013c0c10a7e131c1a58029002e15b431b84ef0a2a069c04c85ed0ba20f8c1328eeb157a009c000877b05ee16a4676823d1aea01840858e4b096a18341a58cff0c75000606082f70a7e15b47758b8d098e0fac00086370696329c014801709de0eb428a8065034d000677580c105ee000404a84c7171a2aec1778b8d01823bac1f580010ba2151438b82fe808f160c1be40018e9607740608b8d1dd60fac2b684c701f215140608b8d1dd60fac07680e7098e17b42e8808506220c9c19185130a121054492875701a6043408c804700022acc351811711b100062f684490bde0002023c919116a240c49c87cd008d03b626385ed0ba209943a180050f0a0eb43f18cc70a1208b2073c5ed01ce03045c68eeb07d6131c07683230a263704042811b19ea04740cd8f82823b30e469e8492823702147c18613049d046655e8dc081f307841d680ed157a30b2076c56d171a17b42e881e1075a1e0c616826501d7155c10d40e78b3a182a060c0e700f203ac3e187430e96167406040eb81ce393472185ed010a1ee42a28b4d0f3a1fc43d987df056e1d2c3b540e79c9a01e426383ef0a8a36345c680210a7e06ec2a289dd00a21f0c3c7859d060e00343fe87f110121f3c1b483e7038502a62d38bc2814f174449285ed12d200ac2e68183014d029609982f0812f056c095401b8a86151401d80a50656029400d842d1b12025c34f8b5b037e039c05481a90076362400d842d05c20d52054cd89003610b4052809701522d6c34f81bf0b4e10ba073c01b085a00ec17083848153294c07640979a6a17e400d842d0d520eea01dc01b085a02a404b872d007605ac7df403b8a8602a425885cf16e6039c05480970fae1cc406486550c42362449987eb0f2a039c05480970fae1cc406486550c42362449987eb07ca0ffc2e1801b085a12c4075803b0416186421740978152025c28783e4812f362407c80a51ac6025a07cc54301ce02a46c4801b085a12c407587710cfe10ba073c0e7015203ce28883e481cf1d5405440dd830e061416740a9815239da060cd3105dd)))) (q (q (ReplayFast.packedGroup 6 0x12b444781291c8e002417a406b84a215c4259806b0efe1a1c0258f72800f0384439825100de0d9c44280e311563bdc43c84b300d61dfc003868680df221407188ab01c221cc03880a503aa01bc0698c1b114a2a0c5ab88790dfe1ae477b406f814a0754038888501c622ac0708873008a1d6c40e85ef01ce229429f8147115213a42a886ff0d1a397c037802910a5039e44f80a503aa01c444280e31156038443980450eb62d5c37f868d0d721b2c0b18ef71986065c43c888f09ea019411a40d3913e038c45587d30e96225c7c88878814b03844398071014a065c29440a580e2221444f804501a602942f781630d221b3c661888f01c221cc2ba875b04a2000411a821b057a0442052c0e110e615d41288b4315aa015c10d82bd0149034e03888a501c221cc07188ab008a15c42948251028e2bd4199818704ba0b3c17a4071910a227c07188ab01c221cc022882d00e2034c0ea844d03fa331c00785ef02c61a443678cc30d7a223a069c82d008a066c022882d01c622ac070887301a60bd412e80ed114a039c5ab40ed81da034e07b80e31156011400785ef019e2d940b1868f0e022d5c06988a481ef038c4558045110a065c07b800f0bde058c34786910e021b3c2a885b11532104207bc197035203b602282f504ba038c455882d01c221cc29f88a909d21544073c6ff0e061a34342827104820802038c82d01c622ac0228071032e039c22689f901ca2292073c0e301c221cc00781490bce375417740e581c622ac101867d0df6154427480e680e303b4038804501c622ac416800f089a27e43a588a480e3038c45580ed110a21e407b80f900e20dec2568b43114a0f1c760407181c622ac007887905ea20b402280171d5e01c40408379095a3e34078810101c903e607180f91156003c226882d008a066c58940f9801e07c40f9808f1cb903de07188ab01da003c22680f7162a2c946d483c681ef038c45580ed001e113407c80f7189903e600781f103e601fc7aa40ed905a038c2f780cf029203e4076807300ea2b34040801706ee2d940fc8b8281db033c2f780ed073a0e6c3d58e6f078d03e62f7882d008a03dc341816281ef20b40cd804481db033c2f7882d008a066c5b240eb862e3b62073c53f115103965a188a481c701140ee81d9031e214c15e82a51151038630b889e8183033c0b98d4901810366416844d1f5a2c3a069cc2d02b900a62e887e303ba205c2b68cc704a2078c6fb81571a9e1c7c55d85a909ea14fc7138513005206ba068c7e3092a1d0a064ca651555031e30b8a2c8187184c05fc0c3049202fc2fa817d10760684141871b0172273c77587c3102a1d3409740c3881a17d40be80bf0bda185446a8b8b0f6e20ec0fb800f141a216427381db048502fe08a80bf0606036205cc0850bee337c2d58796812f117c1728d1a810f042443c406f808a372c17a403b82fe00ea02ecafb043100ee016803908ea00ec5e9403986a600b415e803880b7157c13082d2807300e45e385eb07f6174c3b188dd0ae2016a01cc5eb005a0fec066857109be10dc01c405b84a218e4591404b9bde087a021c207145207d201cc2bf141e05cc3d181531a92309201ac7a5054a1e72018ca0f057622a409f8979054a26b2016c02d00620fec2e985230be6182a016c02d006a151a017c50506be21da016c031005e17cc2e985750eba13c427780390096344c02180e3051e1bf4063805b005a092c54680c280b700c43ae804b0aea344c02180e3071a13bc37e80c700720a3c07284f1006a00bc2f9879f0186092c02e817100b5010e01883fb00861d74025857509e217cc11b829e809700c46c3403980621d7427784f107f6010c2ba80350be6021414d80e3013212bc2588039034608dc04480e6807315d40088079010e344c22883ef0a1a0eda01ac0390aea00d423a803107f61d74021850d1a2611aa01ccf97006a11d4018802f0be60fec2e98603095e12c425484210eba0c04025844f007204f4296404b89f618f400a8500807317cc01c403588ea00c401785f307f63ccc7d982dd18061cb4301875d0c5606240378035047600e629380c2806b17cc0218237018500c60008035007200c4134826704ca00bc1fd8475012e1f64601403580720d4c01a4039806209a41338265005e012c01c403584ce00bc1fd8035035a3e8478a86030157099c13285f305ee2a041298af480b737dc160403584ca00bc018826707f600d4214857100dd00d60428265005e00c4084803504ce180c1258d1300b6082404a80ab02060b02055c0ab16463522055c7471a0a1a7c382405b8c06099c132802f0be60fec2e98af5028208f451e404b895e15dc59e80ab17be00ac06583050ff100e6018803504d2099c13285c9005e0fec2578577167a02ac5ef802b01960c3c595837100b500c62e98571067215c426f803104ce09a401c804b00560bf401a83fb00b602e42588138817315c4018826704d200e4025802b05fa0fec2e984bf0e6617cc0428459051a2ef201cc02f04ca099c243851304ce00bc1328487035a00c61338265005e00dc0188486806b00bc1328267006a02ac04b84750b923a1c2b8813d0172121c019822704a200e205cc02d00ba019c11381d10aae040a055c3fb0aee01a407b80330495025e1fd8b3b0c0612c409e8c030ce601ba01ac571006a) (q (ReplayFast.packedGroup 6 0x282405f891d007621f404980b9064a065c49788d48127184c30a8001141202fc48e803b12150236309808500f218544fe85d91a2e17da03cc613010a0c0c03c89cf0afe17da03cc07900ae1f0c3a18613099e0004049812f0119024e3be80c30fe90236000807900ae0c0c03c82f30c261d0c41d825d098a03542f685f5010a036c7a882710d221b3c04684af012e1ab405c85d714e1023641d85f510fa0fd473f82b71022104203cc2650bda1d0c305807905a22bcc0ec80ff0162203c31f40798c2618542fa808503b201e40008f0f1416030c2eb891d0bee00ec48d4079939e159a004c5eb1c5e3d64553800f0932133c0868efd0011016623f802d090101265a180d10685010e03588a8805f2bc4021802f09fa150c03c896711fe01644a98085035206740244059805e0674017807911fe010c4b3866f00b101e6046802f033a016403c8cc50de21a4c27e81a9008607fc15c8ead18a209144cf408d811a117c2a1802f033a016403c8cc50de21a4c042827104b201dc27e81a9008621a412283d6811b00bc0ce8079010a13f40d480430e7209144344079805e209a03bc5e30b9e0cb453a40598a862624021802f09fa28144a081a103520abc024c24518a217ec39c804907ad012e2ee851a8087010c39e80b28087010c02c801b0bf6012c0408079056101667ce80928097178c01784fd0352010c14e80e30ec601dc35181ce80870aac2a0402f8bc615c404d8601005e006c128878f072635f42c6858f008e03844898abb0bf6341c27a804b0ec6010a023c73d1bed00be2f18b8b01361804076809b008e180406c80eb0e7a150c0178637097e01640468baf0bf61ec2046c86902ca2242017c09b01f60364075873d00b200bc18c808d05c620ea046c31908da02340b282e312cd023661085fb185d011e04d860101b203ac1bf873d011a15c427e80f7008e03b407c823f063200ba07cc5710c02011c30f81e10e1e11c410f4047808e32d207bc09b0c020364075837f0e7a023403e854309fa18dc7cb80cd07321b8c3e0811701db23a430b88d281d7026c27e86dd0139039e2fd83b6813b18042f1809d01c2178c03f8ad681c32af41f581fb0121027655e857104462aec1f58b8b019a087c1b78f0303c1026e04d8fbf0e7a03840718b228137026c01d8f97096a13f468484c7013a01f411a409d89fa34242f18ad7157a018404f816d01c1026e073809b013a0bbc07040e787de253c74c40e580363712071c5fb00350386324886881b31ed430b87e6805300a402b40d594c602fc49f40d39b16043205ec5ed04ca0fca052c7130629025614e82a48113178c3068585096e0a6203ac5ed0bc60af402d40738992132c559407194e206d44e2406f915217f413a84b900d5016e2f180070c26014c17585e90bda0d9404485c10bc6016c037800b036a092441d8909138a066c0388cf302c226a41078d971e720d340b7851306ad01c62f68249138a20ec2f485d510fa26bc19286ad1d4a052c42c406f8bc617b42f488a917ee3e0c2f485e31152096c3098a3b128d016e1b2806f00b622a2037c00b00d606d430989b880d726fc152898480b7184c52b4053828e02141508d7d046215142ce80590112013e0d481ce805f02844fa4009821e0434009805a800f00bc452800701c622ac0228053078e0024027847f18d61cb405e8311149a058a027c007001212a43618367009d002607188ab005e2294273889f001201140a9818b009e223a029c0e3115600bc45284e7113e00240038045036e00e40c5888e809f038c455802f114a139c0048879000e1d6c01c8235078e03ac03e882d005e229407188ab0012001c0708873008a014c02787d5096205b417a8753027500be44f800901c622ac00380451e7200bc0db853f007222a40cc888e805f038443980e3115601ac037802f089a3d641198eb502be0bb2017c04501c221cc0038009105a01ac01780e300de013c0a3819b1642039411980d502a500be2b68cf91da201d450d801717f2066c017406f8ada3a2c1268a2880d7227c40e8009009e01144168879000e0c44190832907ce3ec436086851942038c455875b03aa2b142264009819a001e02280070bde01ac41680090da21a4c0cd81628013227c0048007019e17bc0378367110a1d6c661888f046a0fb46858897162e360418884e109ba33445ac406b913e001c2f78885008a01ac0cb81630d221b3c661888f001215dc03783670eb608d403283ed17fe0eb444b8311162d01ae00480070bde221444f80e110e601143ad84f5011203f403282a105ea08d45f3888e801301ac0708873001220b407e808900ae0af2035c0e300de054c02280070bde221444f819702c61a443678cc3154e223a004c879000e033c2f7881d00de038c0fb805500e6052403f809509ae33e47688075002a07bc542838116ce2e140fc8b7e800f01bc44280e311560114003882d001e0bd412e800910f2054c2568b43114a0f1c18d810101b216dc07887868013001c07188ab001e1134259856f1aee112471a8b43078e2062003c06f01c6001c3a587d302a5001e45280e110e601bc1b380e3008a15c412880070de21a4c00481d509b63a0c0a9819715da041417a8f6f1b91002645280070dde1b3c373869701c221cc0378367110a227c07180450eb601ac43c81530502) (ReplayFast.packedGroup 6 0x18403284c5006a1f0c12489bb036e0144309870900cd0196032806f0212065c03084c500a200d4038858b139e184c41d88590afe1b143564071806a01940378109032e018426280510f8609244dd82630c26019e033883a80df018403284c5139e17d46bf80cf08f60124545406580ca3cdc032833b00c2132c26485f501222e343864065867601cc030ce370e860924028803500c2184c41d89c514e621640db8761054e21f453884e900ca23ac72f8aa9064a1a2452a845f0bd601c406b40658ae212b473840618e860144032806f01e2092401a8613008a27144a28a7310b21d8415385db0596018434c85790e3a2f344e785f680df12b47184065806a01942474067938a2a2442c40658956019c03285790c1d019e3a18249006a32ec66a89cf0c26011447589c510fa0a9c19240658ec21d0c0288249006a03c4309806194e2251453988590eb22f62028cf65154e17d403a80510c160af402cc1dd198e099459b808d03ce3892028c075045501362f58d571c96028c7dd853516a500e6309804510fa130442c8759064a22c451d88e6806b174401c80350a222bb201ac035009200d42fa8a990072065c309804510fa0acc13b85ad0e49012630980451cfe21f201cc5d11a6e003201ac4a9013200ca011c61710c9000601c8545008600045078197006a01e438d868b012e008c01a40398a8a001a01ac54500860004507853f1a1a0aec00587a3115209d40da89a68033094c7a340018a8a000400c867100861d2c3d1807e803300042a2857508fe17ac689801900ca3bac56b40198aea344c2638dc10232167465640018002006429f8545001a22a42e885ed171a1f0c01186a9171615e42ce80390bba00d441d885914f60d0412e84e91c320fc40d88744806b151400680010072010c01a83e7059900e60218a5b140100d600c87c30b3617b429f80010d52151400688a90682119c02c8d108003000400c4031805a1d5c25a40198a8a010c15f85750a7e334c00c800d0a8a14fc018800b04ea002c45481b5015e26b41f38ae6806315140218802803314fc2a2800d1152010c33381bd141e0aec00580390032329c0e28776803314fc33381bd0a8a010c50782bb0062003401a84470072002c4548575003216a45d184df036a25643f98b88803314fc33381bd0a8a010c15d8019007316740e740198a8a14fc00680431a66283c15d80350b82172400c85750ba2181425a8039031a01f201ac0310a7e151400688a90cce06f40218d3309de0aec01a85c100c22d0c033812d026a00ac05d8ad6806315d43338019043e169c69984ef0a7e06f40068545008600c40ae824a80871e3c08380298052003a011c0010091008627282130dea088200fc4c70139004615d8042801f151404380010022003c6a0853f171a3874353400f80022e340358f750a7e004400f809b011e17b400784490ba200843a18541004614242e684911685008e0548c7a804315b40588081171a00042f6808f0ba216742d38ab31bce182403784d108c22ffc0f0830b1035007e010801f03761a9a008c0010a7e004428985ed0d52368c3e14011813600040358f75001e172c2e485d10a7e17b45c681b1002202c4699841500de095463d401180d60134008802300a20c1c23e8b0b18f6020c53440b1971a2ce4048409b8bda000429f86a900d63dd45c685d10f861d0c2ce859b0996106463d85130775003e04785d1001e0c5204bc613014d021e035800108f501fe50782c1018101be03f806b0a8a14fc51281bb1eea11dc5078c7b128616743e182ba80d7151401987a3000d00f6066856d0bd200cc2f58675011e17b43d185e30b863b2c01e84a9094a340c66982bb141e22a4035800b04ea0d045e0827d134d00f604780331d9615b42f485eb0cea17b42f182bb141e1e8c2e1803d0bd2178c45485ed0bd6181c73c806b00160d040378cf0807b15b433a82bb141e1e8c454807d0a2634346a0803d00d6002c768806f0062294c38380ef101a1464678407d915201f46318ceb19ee14640e6800b1b26332a03ec8a90e820d0463081c5039a002c6c98cc88067151401985090a7e31d40b08006806715b41f2808f0a7e00cc246872d0a8a11fa019c097016202cc03e83fb0002163429f856d0ba215142cd80330a2a13bc029834b057a0eda019c0331e5901f6045808f012e1634530856d1d16026c0598001008208d403e80b907f602c41f285d1180611d405f81eb0c8e051c15e813f010e142c6a18d4104de0fda05fc0b3180611d42b6808b011e025c2c68e8b01360004020823504aa0bea05cc3eb1abd02ce04b80b115ba359a058c0970a7e178c2f58e1708fe368a04dc009059e17145864097811e15b40458e8b15a215b43318d330a8a026c058860b0b860f946a080cb012d02c604d87c300821514045853f015215b42e885eb098e32b41fd8ab31e5a1454285830c8137198c2b687750f86151400a801304de0fdc30585c3012f11fc213408f89da0cf40478ae5012e34cc6f58dff1e2e14da04bc08f18b20c8c098408f98b2161c19e84ed15ca023c6998dff0a6e0554098408f8a8a3164572833d0a7e15b42e88c75011e33b451c83971449023e1c8869f1f1607b2045c08b011e163c7c440939b2e3504204408d9e4a2cda03cc0850c2a184c03c8b8d1076023400084c71dd6))) (q (q (ReplayFast.packedGroup 6 0x3403a8015096a031402d802d0c1618342cd859d0996125404882d3013e083415c81ce805b007c005805b02e500562b8803b09be00dc00a804715a500562b8801f09be00ec01b82a903b229d403a8001002a091c6e2401f8002264c01e803f008a00fc02b80010ae207640168eeb1f2e3424055801f00ee12d40188ce504be1dcc026404580ae05cc042800103b21aa417a804504ba1784032889911420174444406581d21cba01ec03f00ae021400081d9114600f401d86a902e60ebc001889d114e223402ec34108ce308c2fd8c328093248450b804913b1013e3068ee7158100a65538a748027043425d80b700c900360008d088017000c2f18029011e35f40ec8545001601f4009800d012e29d42cd80790146368a014c0030bc6039401484391c5d00a626380030bc6151477580290ae2342455e817f010e0172014c0030bc603940ec80730a8a17ec04b804e801700a400185e3001611d46e2400b811e000c2f18add00fa025400185e3012e076414e8053001634d40478545039e06a403383530836105c03686e500e21ea2033c36f1b160204033826e812f2bc4001409580520ae203cc079066100a6014800280cb3594032408f8006178c07280031afa165c047407380e60702047c1d90006178c03e8095012e023c23c40a38c46039c0e387ec811f097c04780a2812f178c04b82f8802f005c63d408f811e1f2200ac015077501f647880028073183403e860a806f00044c9402b800234246c5836f01ba05740158069006e0eb2008c0390021029601c80c0814300e4454409d807226b2046c0391255018e01c8978808300e44f9403f8bda1d0c57981d904ca0b44000807509360344046810c8047018c5dd401b90fa1514384883b00a6006c18c82e3107620a440a87bf0472214438988588037151444c40178a8a006c44c854508be150c00d82e110fa20ec02081a900a60c641718017102a0144195401b88be006c011401791320c641b18017007e31c2011c46d00450106384846d052e0102021c5e3085a0d0423386a90085026e2a28a708133247451f89a080b700246fb403f80a6077c697830918be151c2d3846918aa35140e48c3e802f31b41ad8c72802b014c0734013802a004c00b805b04de10240324031807e00c2026c03f0099003601f800c812f00fc2c94095807e35fa049c03f0149017601f805c811f00fc162408d807e1a6a045c03f0361021e01f88dc810300fc31e407f807e2bb203ec03f058d01e601f827e80eb00fc5a44073807e363a038c03f0e29019e01f8d4280cb00fc2e64061807e181202dc015002e13ea02cc03f1a4d00be41d846d081d001e0178003800e000c3d14051807e38e2001c003000d01260d087e8805f00bc2a28892807f014473685d10ba6016c1ed803f00b22ae417e8d2d1e06012202cc0611cd900fe02d835f00b200fa030c5cf0ba610fc23b403f9cda3da42ff85a9007e2b0a02dc05b18a62afa02dc5d306b2312c56180598b363d7a024c533009101462e785d31531012602481cd03922a3a024cf691526071454f404190fa01040114043866e32aa020c0410072038c52540418072292c0208543136600e4525897d012a2922020c03914960284432801b055611e201ec05311060c644208dd301e900ce019803980061e8a01ac5c5174d00ce2f18006801b366c0e040098052003401a8009007200cc306835d0c1500e600680350012174c795802905da00e456981b7014a0af201ccccf05d9002601d8008806b00a4795800d006a17ac0048aa70ec600e425a809900ca03f201cc035001a3d942f586a3001200a405e870c806b00a401a87430072183201ac0350bda01643e14035805200d41ae860b0073016c38640359e562082014c5e30c16006c2fd86d6801b00342f485910ac61a8c3af8595005100ce35f847f02450036478800d0a8d00a654d8cec801b010c04740038006010c030400380c2003c01e8027006a00f403085d100ce01cc0148051001a00cc00180410bea08d4305859d19a20bea019c061001a000c033804100e61d2c01a803d0ba200a40288d5f089215cc188831f064e00e41508a970a7e336c30580330a12144c2bc85f70e361c8434586c90df2012412c861310761b1c79a81d70c6a2422024c5d10b9a0654203802a80730184006806700e61d2c01a803d0ba200a40288d5f0bea01240a380cf0f4100a6263800380c2003c0308035001a1d2c03980290006019c4e78038800715cc0b084af0cf20c8c001402980e60184006874b1a8200a46fc86b680530c1c0338061007a174401a80290a1601c2014c02900c101ce04780608067176c2eb89b512ae08a4466400d80c2003401a85d1006612d43d7403380660182006c061001a0c1c0148061001a142c03940719a8201c2039c061001a03cc2fa82bd006a018400680671a820c1c01e85d1190a01c63a88093100d019e01e876300c217440528de4807b018404785e90bd617540308035139e00f4309883b00ce216426086ad00e2065c0a2407190fa273c2fb83250e32215c4768c6f11dd019e030803d0c2621f401a808b0ada17ac4e785d50b8a019c16782a11d1617dc188892c80b717ac174805a80df1c24053406780b61d8a032c0d3148d01860ec86ba80a3164c1be40358bea00d45438061098a00d43e18249068a) (ReplayFast.packedGroup 5 0x34237857100fe001c43283f503b2003c4b6896300f600ba007c00f1e0e21aa007c6cd0da21bb4349874f13ae0a544e8400d8a8a21b2004c0050126003400480850bc615143e18b8b0af2003c4ea896b123e017c509400f800a024c00685450bc62e2c3e1857900121d9466286e70df6003c4ad816711ed003e0028093010a151400687650012178c5c58cc50de21a4c03786ef0d9e003c3e185790e862e3400081d90092372413885a5121a16d41b3804b1e0e274c432838700460a4a007c08506921ef43dd85e10f110036000820505560cec0414009800a024c04285e30a8a07645c5896d1422275c2f08a16800b000416c800a80030764000800d001600240098005001e00540088545053a005c0d48a110eca282446b89a3123e0f9c02a81b5188a33e4588401180a600340098009000207640508547057601ac0198313037e2a9c00886a908ee3dd461d4017801e004c000800d03b2151414e8029015a2edc00b86170135005e02981b5054a0a8c2fd894519ca010c49e4015801e00340058013000a002400081d9002a005c031854512e9005e00b854501420234151809c802f28cc49382a313550056020854513dd003e006800b00260014004800103b213f42a3800f002a006400b89f10042266a00cc9290042241a00bc1d900020034004800b002600140078015033e014c14182450cd6074c00b81b5018d005e30b89a8802b258c4bb89510e6e23e2007c00d000200240ec80151076005c45b88f7001e25b200bc1d90002003400480ad002b0c5c029819f042a141c378869304e216cc00a861712121a044654015934a0264482800f1189004e00980330c19004e006800b15ca004c006800b1d7a004c006800b00020c4c2a94013801200040ec815f002e005400c80130a8a01ac02980a48033005c006800b02be04341368025000217ac5d58c88802f15942c38b8b02fe17044054015802e057c0ec80130c0e005200bc009001a1b7a00ac00d001235f415d4009801a002c0008ae51eb2005400482ef0b3a168c030860b0c1e12542e2815f0b5e329200ac00d00162b940008f59000a00cc01c400f862e01540b4400d800200340ec800f0a8e17ec00a8088801b17b40ec80150d52003200ac7c3003200542ce81d9098e0d2c2028001001e06ac6968b8d0bda151c045863b002d00660ec801519fe1d0a00ac001001e07643a1800d0882151c5c681d90bf602d2006c7c30b36000400781a9003a124a000c001171617b401a800a80030004090860b003e002c00a800d00ea15c40ec859b0b3a00ac68780df00320e9c034839b009e1aa41354015803e07640058313037e)) (q (ReplayFast.packedGroup 3 0x764004800b00a21f54189832b000a014c15c80e508f2131c775892f06de0d2c01383b68013000c2a2800103b20214004800d10fa1f541a9870900de1a3c3768899198a226a006c617000d00260018545000e00040048059001e102c30b866d10b2003444c400f800600042a28d091f2e1f8c3a18af3024e04b46a98d7c801b20ec042819f047100262058003000e185c00d4007800600042a280091a12001c60d82050015001e0048571000201fc003835300b20764432800d08de0044064800b010a003a008c3f50022004c4f684ff1419004e1fa8f091a461b341a88a16802320ec6918840801f0004004835300b2) (ReplayFast.packedGroup 0 0x30bc6151400382df0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25137 : (runProg 6 (evenMask 217) (s25137,get4 s25137 0) p25137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h4 h20 h36 h64 h68 h76 h84 h90 h94 h95 h100 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u36 (R u20 (R u4 Z157 4) 20) 36)
  have u8 := (R u36 (R u20 (R u4 Z160 4) 20) 36)
  have u12 := (R u36 (R u20 (R u4 Z161 4) 20) 36)
  have u7 := Z300
  have u71 := Z301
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
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25137 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5623,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z7364 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z4863 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,Z6030,Z1352,Z1352⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z7572,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3530⟩,⟨⟨Z629,(R (R Z5201 u90 90) u112 112),Z629,Z629⟩,⟨(R u65 Z1694 65),Z6932,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7771 u95 95),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u1 Z823 1),(R (R Z5383 u90 90) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z7120,Z1925,Z1925⟩,(R (R Z2850 u56 56) u63 63),Z4236⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4771 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z5718 u112 112),Z1129,Z1129⟩,⟨Z2180,Z7445,Z2180,Z2180⟩,Z3341⟩,⟨⟨Z387,(R (R Z4889 u12 12) u76 76),Z387,Z387⟩,⟨Z1394,Z6410,Z1394,Z1394⟩,⟨(R Z2344 u125 125),Z7606,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3609⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5243,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1746,Z6972,Z1746,Z1746⟩,(R Z2638 u52 52),Z3862⟩,⟨⟨Z882,(R Z5436 u112 112),Z882,Z882⟩,⟨Z1963,Z7174,Z1963,Z1963⟩,(R u120 (R u116 Z2916 116) 120),(R Z4344 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4795 u12 12) u76 76) u90 90),Z194,Z194⟩,⟨Z1182,(R Z5768 u112 112),Z1182,Z1182⟩,⟨Z2222,Z7494,Z2222,Z2222⟩,Z3422⟩,⟨⟨Z459,(R (R Z4945 u90 90) u112 112),Z459,Z459⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6654,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2427 u63 63),Z7662,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3679⟩,⟨⟨Z705,Z5287,Z705,Z705⟩,⟨(R u36 Z1773 36),Z7056,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u116 Z2694 116),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z969,(R Z5481 u112 112),Z969,Z969⟩,⟨(R u7 Z1990 7),Z7250,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2955 121),Z4516⟩⟩,⟨⟨⟨Z287,(R (R Z4824 u12 12) u76 76),Z287,Z287⟩,⟨(R u57 Z1248 57),Z5812,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z7524,Z2243,Z2243⟩,Z3472⟩,⟨⟨(R Z519 u3 3),Z5016,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1611,Z6897,Z1611,Z1611⟩,⟨(R u64 Z2473 64),(R Z7734 u95 95),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3756⟩,⟨⟨(R u71 Z749 71),(R (R Z5333 u90 90) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 (R u4 Z1833 4) 36),Z7084,(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,(R Z2770 u125 125),Z4084⟩,⟨⟨Z1049,(R Z5544 u112 112),Z1049,Z1049⟩,⟨Z2030,Z7301,Z2030,Z2030⟩,(R u57 Z3034 57),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z5632 u112 112),Z1105,Z1105⟩,⟨Z2131,Z7383,Z2131,Z2131⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z329 71),(R (R Z4870 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1365,Z6146,Z1365,Z1365⟩,⟨(R (R Z2316 u46 46) u61 61),Z7584,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3563⟩,⟨⟨Z644,(R Z5215 u112 112),Z644,Z644⟩,⟨(R u65 Z1701 65),Z6939,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),(R Z7786 u95 95),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3825⟩,⟨⟨(R u65 Z847 65),(R Z5392 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7129,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u120 Z2854 120),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),Z5730,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z7455 u95 95),Z2187,Z2187⟩,Z3376⟩,⟨⟨(R u65 Z415 65),(R (R Z4896 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1399 20),Z6470,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u126 Z2380 126),Z7613,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3620⟩,⟨⟨Z683,Z5263,Z683,Z683⟩,⟨Z1758,Z6978,Z1758,Z1758⟩,(R u116 Z2644 116),Z3868⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5457 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1969,Z7185,Z1969,Z1969⟩,(R (R u120 Z2928 120) u128 128),Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4802 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,Z5774,Z1210,Z1210⟩,⟨Z2228,(R Z7503 u95 95),Z2228,Z2228⟩,Z3428⟩,⟨⟨Z484,Z4956,Z484,Z484⟩,⟨(R (R Z1470 u30 30) u61 61),Z6885,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u127 Z2441 127),Z7690,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3708⟩,⟨⟨(R u7 Z714 7),(R Z5294 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1813 u100 100),Z7062,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2719,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R Z5490 u112 112),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u7 Z1996 7),Z7266,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121),Z4536⟩⟩,⟨⟨⟨Z292,(R (R Z4830 u12 12) u76 76),Z292,Z292⟩,⟨(R u121 Z1277 121),(R Z5821 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z7530,Z2248,Z2248⟩,Z3505⟩,⟨⟨(R Z541 u76 76),(R Z5029 u112 112),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1649,Z6909,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z7743,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5345 u90 90) u112 112),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1879,Z7091,Z1879,Z1879⟩,(R u126 Z2806 126),Z4100⟩,⟨⟨Z1058,(R Z5568 u112 112),Z1058,Z1058⟩,⟨(R (R Z2054 u8 8) u56 56),Z7309,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,(R u127 (R u121 Z3055 121) 127),Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4741 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,Z5638,Z1115,Z1115⟩,⟨(R (R Z2159 u46 46) u58 58),Z7405,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4876 u12 12) u76 76) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,Z6354,Z1376,Z1376⟩,⟨Z2322,Z7591,Z2322,Z2322⟩,Z3569⟩,⟨⟨Z650,Z5225,Z650,Z650⟩,⟨Z1712,Z6946,Z1712,Z1712⟩,⟨(R u116 Z2599 116),Z7823,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3837⟩,⟨⟨(R u65 Z854 65),(R (R Z5399 u90 90) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1951,(R Z7139 u95 95),Z1951,Z1951⟩,(R u127 Z2862 127),(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5736 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,Z7469,Z2204,Z2204⟩,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z4930 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1407,(R Z6578 u95 95),Z1407,Z1407⟩,⟨(R u126 Z2393 126),Z7620,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3658⟩,⟨⟨Z691,(R Z5270 u112 112),Z691,Z691⟩,⟨(R Z1762 u100 100),Z6994,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u116 Z2648 116),(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5466 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1974,Z7204,Z1974,Z1974⟩,(R u57 Z2945 57),Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1223 120),(R Z5789 u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2235,Z7512,Z2235,Z2235⟩,Z3445⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4972 u112 112),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z6889,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2449 u112 112),Z7705,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3715⟩,⟨⟨(R u7 Z722 7),(R Z5316 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1817,Z7072,Z1817,Z1817⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z987 4) 20),Z5510,(R u20 (R u4 Z987 4) 20),(R u20 (R u4 Z987 4) 20)⟩,⟨(R u71 Z2012 71),Z7278,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 (R u121 Z2996 121) 126),Z4556⟩⟩,⟨⟨⟨Z296,(R (R Z4834 u12 12) u76 76),Z296,Z296⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5838 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u36 Z2256 36),Z7541,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3517⟩,⟨⟨Z599,(R Z5040 u112 112),Z599,Z599⟩,⟨(R (R Z1658 u94 94) u128 128),Z6919,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z7751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5364 u90 90),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1902,Z7100,Z1902,Z1902⟩,(R u126 (R u120 Z2813 120) 126),Z4212⟩,⟨⟨Z1073,Z5603,Z1073,Z1073⟩,⟨Z2083,Z7328,Z2083,Z2083⟩,(R u121 Z3059 121),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4746 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),Z5645,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2164,Z7419,Z2164,Z2164⟩,Z3319⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4883 u12 12) u76 76) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u95 95),Z6374,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2332,Z7596,Z2332,Z2332⟩,Z3593⟩,⟨⟨Z654,Z5233,Z654,Z654⟩,⟨(R u36 Z1726 36),Z6961,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2632,Z3858⟩,⟨⟨(R u20 Z866 20),(R Z5424 u112 112),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1957,Z7153,Z1957,Z1957⟩,(R u120 Z2908 120),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1165 71),Z5755,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2216,Z7490,Z2216,Z2216⟩,Z3412⟩,⟨⟨(R u65 Z431 65),(R Z4941 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6614,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z7639,Z2402,Z2402⟩,Z3672⟩,⟨⟨(R Z701 u94 94),Z5275,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1766 36),Z7011,(R u36 Z1766 36),(R u36 Z1766 36)⟩,Z2656,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5474 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1981 7),Z7217,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2949 121),(R Z4444 u112 112)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R (R (R Z4819 u12 12) u76 76) u112 112),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨Z1235,(R Z5798 u112 112),Z1235,Z1235⟩,⟨Z2239,Z7516,Z2239,Z2239⟩,Z3456⟩,⟨⟨Z509,Z4989,Z509,Z509⟩,⟨(R Z1577 u63 63),Z6893,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2463,Z7713,Z2463,Z2463⟩,Z3737⟩,⟨⟨(R u71 Z736 71),(R Z5325 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 (R u4 Z1825 4) 36),Z7077,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,Z2764,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z1028,Z5517,Z1028,Z1028⟩,⟨(R u71 Z2019 71),Z7295,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57),Z4572⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z4857 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z5845 u112 112),Z1341,Z1341⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z7552,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3524⟩,⟨⟨Z623,(R Z5197 u90 90),Z623,Z623⟩,⟨(R u1 Z1674 1),Z6925,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2551 121),Z7759,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3789⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5371 u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1921,Z7107,Z1921,Z1921⟩,Z2825,(R Z4226 u112 112)⟩,⟨⟨Z1077,Z5613,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z7338,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3106 116),(R Z4658 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4688,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5625 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2121 121),Z7371,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4864 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨Z2295,Z7578,Z2295,Z2295⟩,Z3531⟩,⟨⟨Z631,(R Z5206 u90 90),Z631,Z631⟩,⟨(R u65 Z1695 65),Z6934,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7776 u95 95),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3809⟩,⟨⟨(R u65 Z840 65),(R Z5385 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,Z7122,Z1928,Z1928⟩,(R Z2851 u63 63),Z4240⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4774 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z5720,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z7446,Z2183,Z2183⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R (R Z4890 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1395,Z6418,Z1395,Z1395⟩,⟨(R Z2345 u125 125),Z7607,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3610⟩,⟨⟨Z679,Z5245,Z679,Z679⟩,⟨Z1755,Z6974,Z1755,Z1755⟩,(R u116 Z2640 116),Z3863⟩,⟨⟨Z897,Z5437,Z897,Z897⟩,⟨Z1965,Z7175,Z1965,Z1965⟩,(R u120 (R u116 Z2917 116) 120),Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5769 u112 112),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2223,Z7495,Z2223,Z2223⟩,Z3424⟩,⟨⟨(R (R Z461 u2 2) u12 12),(R Z4947 u90 90),(R (R Z461 u2 2) u12 12),(R (R Z461 u2 2) u12 12)⟩,⟨Z1447,Z6674,Z1447,Z1447⟩,⟨Z2438,Z7673,Z2438,Z2438⟩,Z3689⟩,⟨⟨(R u7 Z707 7),Z5290,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1777,Z7058,Z1777,Z1777⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u20 Z971 20),Z5486,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1992 7),Z7251,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2956 121),Z4520⟩⟩,⟨⟨⟨Z288,(R (R Z4827 u12 12) u76 76),Z288,Z288⟩,⟨(R u57 Z1250 57),(R Z5817 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z2244 36),Z7525,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3475⟩,⟨⟨Z535,Z5017,Z535,Z535⟩,⟨Z1612,Z6898,Z1612,Z1612⟩,⟨Z2507,(R Z7735 u95 95),Z2507,Z2507⟩,Z3757⟩,⟨⟨Z758,(R Z5341 u90 90),Z758,Z758⟩,⟨(R u36 (R u4 Z1836 4) 36),Z7087,(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,(R Z2771 u125 125),Z4088⟩,⟨⟨Z1051,(R Z5552 u112 112),Z1051,Z1051⟩,⟨(R u36 Z2031 36),Z7302,(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u127 (R u121 Z3045 121) 127),(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4734 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R Z5633 u112 112),Z1106,Z1106⟩,⟨Z2136,Z7398,Z2136,Z2136⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R Z4871 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1369,Z6154,Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7588 u95 95),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z646,Z5220,Z646,Z646⟩,⟨(R u65 Z1703 65),Z6940,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),Z7798,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5395 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7131,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 (R u120 Z2856 120) 127),(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4778 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),(R Z5732 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z7461,Z2188,Z2188⟩,Z3378⟩,⟨⟨(R u65 Z418 65),(R (R Z4899 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1401,Z6474,Z1401,Z1401⟩,⟨(R u126 Z2382 126),Z7614,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨Z685,Z5266,Z685,Z685⟩,⟨(R Z1759 u100 100),Z6986,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u116 Z2645 116),Z3875⟩,⟨⟨(R Z913 u84 84),Z5458,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1971,Z7196,Z1971,Z1971⟩,(R u57 Z2939 57),Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4803 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1212 120),Z5777,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2230,Z7504,Z2230,Z2230⟩,Z3430⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4959 u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6886,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2443 127),Z7691,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3710⟩,⟨⟨(R u7 Z716 7),(R Z5296 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1814 u100 100),Z7063,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2735,(R (R (R Z4022 u12 12) u76 76) u112 112)⟩,⟨⟨(R u20 (R u4 Z978 4) 20),(R Z5492 u112 112),(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨(R u7 Z1997 7),Z7267,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121),Z4540⟩⟩,⟨⟨⟨Z293,(R (R (R Z4831 u12 12) u76 76) u112 112),Z293,Z293⟩,⟨(R u121 Z1279 121),Z5826,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2250 36),(R Z7533 u95 95),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3509⟩,⟨⟨(R Z543 u76 76),(R Z5036 u112 112),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z6911,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2535 121),Z7748,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨Z787,(R Z5346 u90 90),Z787,Z787⟩,⟨Z1893,Z7096,Z1893,Z1893⟩,(R u126 Z2807 126),Z4116⟩,⟨⟨Z1067,Z5598,Z1067,Z1067⟩,⟨(R u120 Z2059 120),Z7314,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u127 (R u121 Z3056 121) 127),Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4742 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,Z5639,Z1118,Z1118⟩,⟨(R (R Z2161 u46 46) u58 58),Z7406,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4877 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1377,Z6358,Z1377,Z1377⟩,⟨Z2323,Z7592,Z2323,Z2323⟩,Z3570⟩,⟨⟨Z651,Z5227,Z651,Z651⟩,⟨Z1720,Z6947,Z1720,Z1720⟩,(R u116 Z2602 116),Z3840⟩,⟨⟨(R u65 Z856 65),(R (R Z5401 u90 90) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1952,Z7145,Z1952,Z1952⟩,(R u127 Z2865 127),(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),Z5738,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z7470,Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u65 Z427 65),Z4933,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u20 Z1409 20),Z6602,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 Z2394 126),Z7622,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3663⟩,⟨⟨Z693,Z5271,Z693,Z693⟩,⟨Z1763,Z6995,Z1763,Z1763⟩,(R u116 Z2649 116),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨Z917,Z5467,Z917,Z917⟩,⟨Z1975,Z7207,Z1975,Z1975⟩,(R u57 Z2946 57),Z4416⟩⟩,⟨⟨⟨Z247,(R (R Z4811 u12 12) u76 76),Z247,Z247⟩,⟨(R u120 Z1224 120),Z5794,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2236,(R Z7513 u95 95),Z2236,Z2236⟩,Z3446⟩,⟨⟨(R Z491 u90 90),Z4983,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6890,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2459,Z7707,Z2459,Z2459⟩,Z3716⟩,⟨⟨(R u7 Z723 7),(R Z5319 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1819 36),Z7074,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2757,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5512,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R u71 Z2013 71),Z7279,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4562 u112 112)⟩⟩,⟨⟨⟨Z297,(R (R Z4836 u12 12) u76 76),Z297,Z297⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5839 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u36 Z2259 36),Z7542,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3519⟩,⟨⟨Z609,(R Z5193 u90 90),Z609,Z609⟩,⟨Z1659,Z6920,Z1659,Z1659⟩,⟨(R u121 Z2544 121),Z7753,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R Z5366 u90 90) u112 112),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1905,Z7101,Z1905,Z1905⟩,(R u126 Z2815 126),Z4216⟩,⟨⟨Z1074,Z5606,Z1074,Z1074⟩,⟨(R u57 Z2086 57),Z7329,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3060 121),(R Z4650 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4747 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),Z5648,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2166,Z7428,Z2166,Z2166⟩,Z3321⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4884 u12 12) u76 76) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u95 95),Z6378,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2334,(R Z7598 u95 95),Z2334,Z2334⟩,Z3594⟩,⟨⟨Z657,Z5237,Z657,Z657⟩,⟨Z1729,Z6963,Z1729,Z1729⟩,(R Z2634 u52 52),Z3859⟩,⟨⟨(R u20 Z875 20),Z5432,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1959,Z7158,Z1959,Z1959⟩,(R u120 (R u116 Z2910 116) 120),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z4792 u12 12) u76 76) u90 90) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z5759,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2217,Z7491,Z2217,Z2217⟩,Z3413⟩,⟨⟨Z436,(R Z4942 u90 90),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),Z6626,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2403,Z7646,Z2403,Z2403⟩,Z3674⟩,⟨⟨(R Z702 u94 94),(R Z5278 u112 112),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1767 36),Z7037,(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2659,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R Z966 u84 84),Z5475,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1984 7),Z7221,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2951 121),Z4448⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z4820 u12 12) u76 76),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨(R u57 Z1239 57),(R Z5800 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2240,Z7517,Z2240,Z2240⟩,Z3469⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5012,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1578 u63 63),Z6894,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u64 Z2464 64),Z7714,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3738⟩,⟨⟨(R u71 Z740 71),(R Z5327 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 (R u4 Z1827 4) 36),Z7078,(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,(R Z2766 u125 125),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5535 u112 112),Z1032,Z1032⟩,⟨(R u71 Z2021 71),Z7297,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57),Z4576⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4859 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1346,(R Z5848 u112 112),Z1346,Z1346⟩,⟨(R (R Z2291 u76 76) u112 112),Z7557,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3525⟩,⟨⟨Z625,(R Z5198 u90 90),Z625,Z625⟩,⟨(R u1 Z1675 1),Z6926,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2556,Z7767,Z2556,Z2556⟩,Z3801⟩,⟨⟨Z811,(R (R Z5375 u90 90) u112 112),Z811,Z811⟩,⟨Z1922,Z7110,Z1922,Z1922⟩,Z2838,(R Z4227 u112 112)⟩,⟨⟨Z1079,Z5615,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z7347,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u116 Z3117 116),(R Z4660 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4704,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5627,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),Z7372,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z325 71),(R (R Z4866 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1359,Z6082,Z1359,Z1359⟩,⟨Z2310,Z7581,Z2310,Z2310⟩,Z3534⟩,⟨⟨Z635,Z5209,Z635,Z635⟩,⟨(R u65 Z1698 65),Z6936,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7777 u95 95),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R Z5388 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z7123,Z1931,Z1931⟩,(R u120 Z2852 120),Z4248⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4775 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),Z5723,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,Z7447,Z2185,Z2185⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R Z4892 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1396 20),Z6426,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2346 u125 125),Z7608,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨Z680,(R Z5261 u112 112),Z680,Z680⟩,⟨Z1756,Z6976,Z1756,Z1756⟩,(R u116 Z2642 116),Z3864⟩,⟨⟨Z909,Z5438,Z909,Z909⟩,⟨Z1966,Z7176,Z1966,Z1966⟩,(R u120 Z2920 120),Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4799 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5770 u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2224,Z7496,Z2224,Z2224⟩,Z3425⟩,⟨⟨(R (R Z462 u2 2) u12 12),Z4953,(R (R Z462 u2 2) u12 12),(R (R Z462 u2 2) u12 12)⟩,⟨Z1461,Z6686,Z1461,Z1461⟩,⟨(R u127 Z2439 127),Z7674,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3696⟩,⟨⟨(R u7 Z710 7),(R Z5292 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1791 u3 3),Z7060,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z5488 u112 112),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u7 Z1993 7),Z7256,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2957 121),(R Z4528 u112 112)⟩⟩,⟨⟨⟨Z289,(R (R Z4828 u12 12) u76 76),Z289,Z289⟩,⟨(R u121 Z1274 121),(R Z5818 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z7526,Z2245,Z2245⟩,Z3501⟩,⟨⟨Z538,Z5021,Z538,Z538⟩,⟨Z1614,Z6900,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z7741,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z774,(R Z5342 u90 90),Z774,Z774⟩,⟨(R (R u36 Z1839 36) u52 52),Z7089,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u126 (R u120 Z2800 120) 126),Z4092⟩,⟨⟨Z1053,(R Z5559 u112 112),Z1053,Z1053⟩,⟨(R u36 Z2035 36),Z7303,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u121 Z3047 121),(R Z4622 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4736 u12 12) u76 76),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1108,(R Z5634 u112 112),Z1108,Z1108⟩,⟨Z2138,Z7401,Z2138,Z2138⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z331 71),(R (R Z4872 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1370,Z6270,Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),Z7589,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3566⟩,⟨⟨Z647,Z5222,Z647,Z647⟩,⟨(R u65 Z1704 65),Z6941,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z7799,Z2596,Z2596⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R (R Z5397 u90 90) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7132,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4279 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4782 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R Z5733 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z7463,Z2189,Z2189⟩,Z3382⟩,⟨⟨(R u65 Z421 65),Z4922,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u20 Z1403 20),Z6542,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u126 Z2384 126),Z7618,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3647⟩,⟨⟨Z687,Z5268,Z687,Z687⟩,⟨(R Z1760 u100 100),Z6988,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u116 Z2646 116),Z3881⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5462,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1972,Z7202,Z1972,Z1972⟩,(R u57 Z2940 57),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4804 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1217 120),Z5781,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2232,Z7506,Z2232,Z2232⟩,Z3441⟩,⟨⟨(R Z488 u76 76),Z4961,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1490,Z6887,Z1490,Z1490⟩,⟨(R u127 Z2444 127),Z7693,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3712⟩,⟨⟨(R u7 Z719 7),Z5303,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1815 u100 100),Z7064,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2740 u54 54) u61 61),(R (R (R Z4024 u12 12) u76 76) u112 112)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),Z5494,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R u71 Z2007 71),Z7272,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u121 Z2964 121) u125 125),Z4546⟩⟩,⟨⟨⟨Z294,(R (R Z4832 u12 12) u76 76),Z294,Z294⟩,⟨(R u121 Z1280 121),Z5830,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2253 36),Z7539,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3512⟩,⟨⟨(R Z544 u76 76),(R Z5037 u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z6912,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2538 121),Z7749,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3780⟩,⟨⟨Z798,(R Z5347 u90 90),Z798,Z798⟩,⟨Z1894,Z7097,Z1894,Z1894⟩,(R u126 (R u120 Z2809 120) 126),(R Z4192 u90 90)⟩,⟨⟨Z1070,(R Z5601 u112 112),Z1070,Z1070⟩,⟨(R u120 Z2072 120),Z7322,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u127 (R u121 Z3057 121) 127),Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4744 u12 12) u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,Z5641,Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),Z7413,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4878 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,Z6362,Z1387,Z1387⟩,⟨Z2325,Z7593,Z2325,Z2325⟩,Z3572⟩,⟨⟨Z652,(R Z5228 u112 112),Z652,Z652⟩,⟨(R u36 Z1723 36),Z6953,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2611,Z3841⟩,⟨⟨Z859,(R Z5406 u90 90),Z859,Z859⟩,⟨Z1954,Z7146,Z1954,Z1954⟩,(R u127 Z2869 127),(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z5741,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z7479,Z2210,Z2210⟩,Z3388⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u20 Z1412 20),Z6606,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2396 u112 112),Z7623,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3668⟩,⟨⟨Z696,Z5272,Z696,Z696⟩,⟨(R Z1764 u100 100),Z6996,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2651,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R u20 Z926 20),Z5468,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1976,Z7209,Z1976,Z1976⟩,(R u57 Z2947 57),Z4440⟩⟩,⟨⟨⟨Z267,(R (R Z4813 u12 12) u76 76),Z267,Z267⟩,⟨(R u120 Z1228 120),(R Z5796 u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2237,Z7514,Z2237,Z2237⟩,Z3447⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4984 u112 112),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6891,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2461,Z7708,Z2461,Z2461⟩,Z3719⟩,⟨⟨(R u7 Z725 7),(R (R Z5320 u90 90) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1820 36),Z7075,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2758,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z1023,Z5515,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z7293,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3018,(R Z4564 u112 112)⟩⟩,⟨⟨⟨Z298,(R (R (R Z4852 u12 12) u76 76) u112 112),Z298,Z298⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5841 u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2271,Z7547,Z2271,Z2271⟩,Z3521⟩,⟨⟨Z620,(R Z5194 u90 90),Z620,Z620⟩,⟨(R u1 Z1666 1),Z6922,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z7754,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨(R Z808 u112 112),(R Z5367 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1919,Z7102,Z1919,Z1919⟩,(R u126 Z2816 126),Z4220⟩,⟨⟨Z1075,Z5609,Z1075,Z1075⟩,⟨(R u57 Z2089 57),Z7333,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3071,(R Z4652 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4749 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),(R Z5710 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,Z7429,Z2173,Z2173⟩,Z3323⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1392 u95 95),Z6382,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2336,(R Z7599 u95 95),Z2336,Z2336⟩,Z3595⟩,⟨⟨Z663,(R Z5240 u112 112),Z663,Z663⟩,⟨Z1743,Z6965,Z1743,Z1743⟩,(R Z2635 u52 52),Z3860⟩,⟨⟨(R u20 Z877 20),Z5433,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1960,Z7162,Z1960,Z1960⟩,(R u120 (R u116 Z2911 116) 120),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5761 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,(R Z7492 u95 95),Z2219,Z2219⟩,Z3415⟩,⟨⟨Z440,(R Z4943 u90 90),Z440,Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6634,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2423,(R Z7654 u95 95),Z2423,Z2423⟩,Z3675⟩,⟨⟨(R Z703 u94 94),Z5279,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1768 36),Z7047,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2665,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R Z967 u84 84),Z5476,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1986 7),Z7232,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2952 121),Z4456⟩⟩,⟨⟨⟨Z285,(R (R Z4821 u12 12) u76 76),Z285,Z285⟩,⟨(R u57 Z1242 57),Z5802,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z7518,Z2241,Z2241⟩,Z3470⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5013,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1579 u63 63),Z6895,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u64 Z2471 64),Z7718,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3739⟩,⟨⟨(R u71 Z742 71),(R Z5329 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1829 36),Z7082,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2767 u125 125),Z4056⟩,⟨⟨Z1046,Z5538,Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z7299,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57),Z4582⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1347,Z5855,Z1347,Z1347⟩,⟨(R (R Z2292 u76 76) u100 100),Z7567,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3527⟩,⟨⟨Z626,(R Z5199 u90 90),Z626,Z626⟩,⟨(R u65 Z1689 65),Z6927,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z7769 u95 95),Z2560,Z2560⟩,Z3803⟩,⟨⟨(R u1 Z814 1),(R Z5376 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,Z7112,Z1923,Z1923⟩,(R Z2848 u56 56),(R Z4228 u112 112)⟩,⟨⟨Z1082,(R Z5618 u112 112),Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z7356,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3120 u128 128),(R Z4668 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4714,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,Z5630,Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z7377,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4869 u12 12) u76 76) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1363,Z6114,Z1363,Z1363⟩,⟨Z2313,Z7582,Z2313,Z2313⟩,Z3546⟩,⟨⟨Z641,Z5211,Z641,Z641⟩,⟨(R u65 Z1700 65),Z6938,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7782 u95 95),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u65 Z845 65),(R (R Z5390 u90 90) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1937,Z7124,Z1937,Z1937⟩,(R u127 (R u120 Z2853 120) 127),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4776 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R Z5725 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,Z7448,Z2186,Z2186⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R Z4894 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1398,Z6462,Z1398,Z1398⟩,⟨(R Z2347 u125 125),Z7612,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3613⟩,⟨⟨Z682,Z5262,Z682,Z682⟩,⟨Z1757,Z6977,Z1757,Z1757⟩,(R u116 Z2643 116),Z3866⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5441,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1968,Z7182,Z1968,Z1968⟩,(R u120 (R u116 Z2923 116) 120),Z4372⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4800 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5772 u112 112),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨Z2226,Z7497,Z2226,Z2226⟩,Z3427⟩,⟨⟨Z473,Z4955,Z473,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),Z6884,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2440,Z7675,Z2440,Z2440⟩,Z3707⟩,⟨⟨(R u7 Z713 7),(R Z5293 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1802,Z7061,Z1802,Z1802⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R u20 Z975 20),(R Z5489 u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u7 Z1995 7),Z7265,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121),Z4532⟩⟩,⟨⟨⟨Z290,(R (R Z4829 u12 12) u76 76),Z290,Z290⟩,⟨(R u121 Z1276 121),(R Z5819 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2247 36),Z7527,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3503⟩,⟨⟨(R Z540 u76 76),(R Z5022 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u64 Z1616 64),Z6901,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2512 57),Z7742,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5344 u90 90),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1871,Z7090,Z1871,Z1871⟩,(R u126 Z2803 126),(R Z4096 u112 112)⟩,⟨⟨Z1054,(R Z5566 u112 112),Z1054,Z1054⟩,⟨(R u36 Z2041 36),Z7308,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u121 Z3048 121),(R Z4624 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4738 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5636 u112 112),Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7402 u95 95),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z332 71),(R (R Z4874 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,Z6350,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z7590,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3568⟩,⟨⟨Z649,Z5224,Z649,Z649⟩,⟨Z1706,Z6942,Z1706,Z1706⟩,⟨(R u116 Z2598 116),Z7808,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3835⟩,⟨⟨(R u65 Z853 65),(R (R Z5398 u90 90) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7133,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R Z5734 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z7464,Z2198,Z2198⟩,Z3384⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1405 20),Z6550,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u126 Z2391 126),Z7619,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3651⟩,⟨⟨Z689,Z5269,Z689,Z689⟩,⟨(R Z1761 u100 100),Z6993,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u116 Z2647 116),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),Z5464,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1973,Z7203,Z1973,Z1973⟩,(R u57 Z2941 57),Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4805 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,Z5784,Z1222,Z1222⟩,⟨Z2233,Z7508,Z2233,Z2233⟩,Z3443⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4964,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6888,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u127 Z2446 127),(R Z7699 u95 95),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3713⟩,⟨⟨(R u7 Z720 7),Z5308,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u100 100),Z7070,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z984 4) 20),Z5497,(R u20 (R u4 Z984 4) 20),(R u20 (R u4 Z984 4) 20)⟩,⟨(R u71 Z2010 71),Z7273,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2992 121) 126),Z4548⟩⟩,⟨⟨⟨Z295,(R (R Z4833 u12 12) u76 76),Z295,Z295⟩,⟨(R Z1282 u90 90),Z5833,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2254,Z7540,Z2254,Z2254⟩,Z3515⟩,⟨⟨Z545,(R Z5038 u112 112),Z545,Z545⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6918,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z7750,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩,⟨⟨(R Z805 u76 76),(R Z5350 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1897,Z7099,Z1897,Z1897⟩,(R u126 (R u120 Z2812 120) 126),Z4200⟩,⟨⟨Z1072,Z5602,Z1072,Z1072⟩,⟨(R (R Z2078 u100 100) u112 112),Z7326,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u121 Z3058 121),Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4745 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u94 94),Z5643,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2163,Z7417,Z2163,Z2163⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4881 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1388 u95 95),Z6370,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2330,Z7594,Z2330,Z2330⟩,Z3589⟩,⟨⟨Z653,Z5231,Z653,Z653⟩,⟨(R u36 Z1724 36),Z6955,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2613,Z3854⟩,⟨⟨Z864,(R Z5413 u90 90),Z864,Z864⟩,⟨Z1955,Z7147,Z1955,Z1955⟩,(R u120 (R u116 Z2905 116) 120),(R Z4300 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5754 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,Z7489,Z2212,Z2212⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R Z4939 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,Z6610,Z1427,Z1427⟩,⟨Z2401,Z7637,Z2401,Z2401⟩,Z3670⟩,⟨⟨(R Z699 u94 94),Z5273,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1765,(R Z7003 u95 95),Z1765,Z1765⟩,Z2655,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R Z943 u3 3),Z5471,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1977,Z7216,Z1977,Z1977⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z4817 u12 12) u76 76),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨(R Z1229 u84 84),(R Z5797 u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2238,Z7515,Z2238,Z2238⟩,Z3454⟩,⟨⟨Z493,Z4985,Z493,Z493⟩,⟨Z1574,(R Z6892 u95 95),Z1574,Z1574⟩,⟨(R u64 Z2462 64),Z7712,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3733⟩,⟨⟨(R u71 Z733 71),(R Z5322 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 (R u4 Z1822 4) 36),Z7076,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,Z2761,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z1025,Z5516,Z1025,Z1025⟩,⟨(R u71 Z2018 71),Z7294,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57),Z4568⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R Z4854 u12 12) u76 76),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5843 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7548,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3522⟩,⟨⟨Z621,(R Z5195 u90 90),Z621,Z621⟩,⟨(R u1 Z1672 1),Z6924,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z7758,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3787⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5368 u90 90),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1920,Z7103,Z1920,Z1920⟩,(R u126 Z2818 126),Z4224⟩,⟨⟨Z1076,(R Z5610 u112 112),Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z7337,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3095 u52 52) u58 58),(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),Z5715,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z7438,Z2177,Z2177⟩,Z3326⟩,⟨⟨(R Z386 u68 68),(R (R (R Z4887 u12 12) u76 76) u112 112),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1393 u95 95),Z6406,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2342 u125 125),Z7605,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3608⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5241,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,Z6967,Z1744,Z1744⟩,(R Z2637 u52 52),Z3861⟩,⟨⟨(R u20 Z879 20),Z5435,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1961,Z7173,Z1961,Z1961⟩,(R u120 Z2914 120),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5766,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,Z7493,Z2220,Z2220⟩,Z3417⟩,⟨⟨Z446,(R Z4944 u90 90),Z446,Z446⟩,⟨(R (R Z1445 u76 76) u84 84),Z6638,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2426 u63 63),Z7661,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3677⟩,⟨⟨(R Z704 u94 94),(R Z5285 u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1770 36),Z7055,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u120 (R u116 Z2693 116) 120),(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R Z968 u84 84),Z5479,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1987 7),Z7242,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2953 121),Z4464⟩⟩,⟨⟨⟨Z286,(R (R Z4822 u12 12) u76 76),Z286,Z286⟩,⟨(R u57 Z1245 57),Z5805,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z7523,Z2242,Z2242⟩,Z3471⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R Z5014 u112 112),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1606,Z6896,Z1606,Z1606⟩,⟨Z2472,Z7720,Z2472,Z2472⟩,Z3754⟩,⟨⟨(R u71 Z746 71),(R Z5332 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z7083,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,(R Z2769 u125 125),Z4080⟩,⟨⟨Z1047,Z5542,Z1047,Z1047⟩,⟨(R u71 Z2023 71),Z7300,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57),Z4584⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4862 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1349,Z5858,Z1349,Z1349⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z7568,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3528⟩,⟨⟨Z628,(R Z5200 u90 90),Z628,Z628⟩,⟨(R u65 Z1692 65),Z6928,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7770 u95 95),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3805⟩,⟨⟨(R u1 Z817 1),(R Z5380 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z7113,Z1924,Z1924⟩,(R (R Z2849 u56 56) u63 63),Z4232⟩,⟨⟨Z1088,Z5620,Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z7359,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3204 126),Z4676⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25137 ok25137)
