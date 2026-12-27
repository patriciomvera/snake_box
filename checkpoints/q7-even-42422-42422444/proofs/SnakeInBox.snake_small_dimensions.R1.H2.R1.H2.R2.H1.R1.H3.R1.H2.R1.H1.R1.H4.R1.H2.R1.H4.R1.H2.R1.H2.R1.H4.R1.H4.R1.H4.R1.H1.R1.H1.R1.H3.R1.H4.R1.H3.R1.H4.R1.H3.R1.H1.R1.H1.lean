import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s31672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 10625473221738958618640) (lf 9150638988642703196188) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685058221) (lf 7010501413119470108680) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 7674737338654227218470) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9740205138888510980100) (lf 1116976279800709144) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 109963377180726) (lf 11879637157) (lf 11879637157)) (node (lf 13490495621) (lf 7305577262904345001996) (lf 13490495621) (lf 13490495621)) (lf 110621361574202983892762670)) (node (node (lf 11879456909) (lf 1106006) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8486529204579442917448) (lf 16040468655) (lf 16040468655)) (node (lf 15906513093) (lf 7305604288900155785236) (lf 15906513093) (lf 15906513093)) (lf 140754200477880)) (node (node (lf 18143619751945) (lf 98966247473176) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437260579116744491030) (lf 1117021358905032810) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 828750302701420570) (lf 1794139) (lf 1794139)) (lf 3277089))) (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 9150485875051465343020) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028272) (lf 828755799051681800) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121000009) (lf 8781541988576371720240) (lf 8121000009) (lf 8121000009))) (node (node (lf 1269899) (lf 900814488306286603) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 8634103147273783115830) (lf 1400875) (lf 1400875)) (node (lf 127007083520195) (lf 7305604284502109274124) (lf 127007083520195) (lf 127007083520195)) (lf 7584210993)) (node (node (lf 10403094675) (lf 1080983766665396314) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 16107044950) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 936849887495585812) (lf 7449731143) (lf 7449731143)) (lf 3187075)) (node (node (lf 12416393365) (lf 8855419023669752184856) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322663) (lf 8190984947447971807240) (lf 135802505322663) (lf 135802505322663)) (node (lf 23354621980) (lf 7453232291282698944544) (lf 23354621980) (lf 23354621980)) (lf 3440941))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 1080958477025542188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545760) (lf 909828288926007304) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407411962027) (lf 7453376426261984362564) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 6346382602072256233604) (lf 1035926879670681652) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 12885606464) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 7453232280287582666764) (lf 44535120437257) (lf 44535120437257)) (lf 974947)) (node (node (lf 10268876947) (lf 1106046) (lf 10268876947) (lf 10268876947)) (node (lf 1466419) (lf 8486529214475047567450) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540187664) (lf 7305631311597431685142) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293449)) (node (node (lf 18143888236557) (lf 94568469331996) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639129) (lf 7010438362724686807048) (lf 12416639129) (lf 12416639129)) (node (lf 7181459523) (lf 7305793446681575456800) (lf 7181459523) (lf 7181459523)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 8855419039062914973748) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 7674737322161552801800) (lf 15235342531) (lf 15235342531)) (lf 15906676909)) (node (node (lf 1695879) (lf 100064014286859) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 8855491103254022799424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328519692063694858) (lf 8781541968785162420236) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 8121147447)) (node (node (lf 47830836387863) (lf 1117019160754192486) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 15704506474) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 6494019608349008805910) (lf 14698569875) (lf 14698569875)) (lf 3227927)) (node (node (lf 846764701413179532) (lf 1026906483659030556) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819259563) (lf 8191047997842755108872) (lf 12819259563) (lf 12819259563)) (node (lf 129757741859012) (lf 8781442902787499622436) (lf 129757741859012) (lf 129757741859012)) (lf 3227975)))) (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 8043591158634331406380) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823350956087) (lf 8191093033839028895752) (lf 69823350956087) (lf 69823350956087)) (node (lf 1071983720075411622) (lf 7010555475006696325162) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10268778629) (lf 864776899690758172) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 12214517814) (lf 11879637129) (lf 11879637129)) (node (lf 15369543813) (lf 8781316788803793485836) (lf 15369543813) (lf 15369543813)) (lf 132507192058063)) (node (node (lf 14026940553) (lf 125351037157387) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 8855473093253559795784) (lf 12819226791) (lf 12819226791)) (node (lf 129756332376204) (lf 828750302298767380) (lf 129756332376204) (lf 129756332376204)) (lf 17181802684)) (node (node (lf 88520954929301) (lf 8855301930079440338968) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503480342) (lf 5682227753418909384712) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6107521051) (lf 891813891624452122) (lf 6107521051) (lf 6107521051)) (lf 3211559))) (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 119858310889516) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 7674611221371986198536) (lf 106115691421873) (lf 106115691421873)) (node (lf 1621361843396968520) (lf 891820490707484740) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 24740957921293) (lf 1053936877918584843) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745468587) (lf 9150620988537844842550) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 6272613637970259607564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192107217)) (node (node (lf 12013723795) (lf 15301640203) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 1117018059967332438) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966989007) (lf 7674728321559367811092) (lf 14966989007) (lf 14966989007)) (lf 3260675)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 6124985639985762959368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364418639) (lf 7305676353091263610912) (lf 69825364418639) (lf 69825364418639)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 7379562419573154644020) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 7231979435594699227144) (lf 1597507) (lf 1597507)) (node (lf 1071986469458690218) (lf 8191291225207982391364) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647185) (lf 864791188308672523) (lf 647185) (lf 647185)) (node (lf 1351106279510409228) (lf 9150566950839874437184) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490512069) (lf 7453250294686092181516) (lf 13490512069) (lf 13490512069)) (lf 1666396739890462770)) (node (node (lf 86321931657349) (lf 1035953267949748324) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282405043) (lf 1117012562812010586) (lf 12282405043) (lf 12282405043)) (node (lf 14027399313) (lf 8781370837496880168982) (lf 14027399313) (lf 14027399313)) (lf 3244301)) (node (node (lf 2214830093) (lf 8855247889082935050268) (lf 2214830093) (lf 2214830093)) (node (lf 106115288703129) (lf 7674521149379438624776) (lf 106115288703129) (lf 106115288703129)) (node (lf 15369789603) (lf 8191246169420499304480) (lf 15369789603) (lf 15369789603)) (lf 3309887))) (node (node (node (lf 73735) (lf 819738704393715736) (lf 73735) (lf 73735)) (node (lf 10847144912193109417990) (lf 131953475846196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 8191264170624869285896) (lf 1613893) (lf 1613893)) (lf 69826572574827)) (node (node (lf 1140957193) (lf 1026926274868150283) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 1035937872303800392) (lf 3288719399) (lf 3288719399)) (node (lf 15772278987) (lf 6124994653782087483412) (lf 15772278987) (lf 15772278987)) (lf 7986798679)) (node (node (lf 84023517438318590189256710) (lf 128651317035019) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 8855473108646722584676) (lf 103916265447589) (lf 103916265447589)) (node (lf 14094467220) (lf 882806692101259286) (lf 14094467220) (lf 14094467220)) (lf 3408153)) (node (node (lf 6375612447) (lf 8855419025868775440412) (lf 6375612447) (lf 6375612447)) (node (lf 104466222563498) (lf 6493974564656153624584) (lf 104466222563498) (lf 104466222563498)) (node (lf 129757741613220) (lf 1071957877390688292) (lf 129757741613220) (lf 129757741613220)) (lf 3162443)))) (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 105563922071704) (lf 9150404810258172526636) (lf 105563922071704) (lf 105563922071704)) (node (lf 11732696719070564040734) (lf 7010510420318724866056) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7584145509) (lf 999900283755282474) (lf 7584145509) (lf 7584145509))) (node (node (lf 13490135177) (lf 1026906486276390940) (lf 13490135177) (lf 13490135177)) (node (lf 12416491657) (lf 8855419040162426601526) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 6493929530858903093260) (lf 47834058006599) (lf 47834058006599)) (lf 1080995317913796814)) (node (node (lf 7674638256168252833928) (lf 136348770959446) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 1053952272424058952) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 7453205263087864905748) (lf 5436465227) (lf 5436465227)) (lf 1720444884563509310)) (node (node (lf 101715631349911) (lf 8855337958876459368472) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 6272523563778688778248) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 7674728324857902694426) (lf 122610245001371) (lf 122610245001371)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3342703) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 126455380754476) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 7231916385199915925512) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076801099) (lf 909835988728627270) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9731940485) (lf 864790088797028363) (lf 9731940485) (lf 9731940485)) (node (lf 11745452195) (lf 9150666024534118629430) (lf 11745452195) (lf 11745452195)) (node (lf 1646665) (lf 7305631306099873546252) (lf 1646665) (lf 1646665)) (lf 132507057660081)) (node (node (lf 7748434236364146507923) (lf 15704580202) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 131949851967574) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 8781587009179482718228) (lf 16040714443) (lf 16040714443)) (lf 3482023)) (node (node (lf 10404368998033136959498) (lf 8855464059666025971736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653868811560468630) (lf 7453151213295266594824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967062734) (lf 7674638256163890004000) (lf 14967062734) (lf 14967062734)) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 8412616116499787612212) (lf 12148056197) (lf 12148056197)) (node (lf 5570650179) (lf 8191210127429340741640) (lf 5570650179) (lf 5570650179)) (node (lf 16175177963) (lf 8781587036667273412678) (lf 16175177963) (lf 16175177963))) (node (node (lf 81605370723245044590002182) (lf 12214255627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 131954281152576) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027399365) (lf 891813890684928012) (lf 14027399365) (lf 14027399365)) (lf 1859795)) (node (node (lf 10268876933) (lf 1117018060974129252) (lf 10268876933) (lf 10268876933)) (node (lf 1499315) (lf 136354743648356) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 8781388851895389683734) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 88521223397517) (lf 105563585773596) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 6125012661583527231496) (lf 12953526425) (lf 12953526425)) (node (lf 15772442819) (lf 828755800930730020) (lf 15772442819) (lf 15772442819)) (lf 3440961))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 1026919679543509044) (lf 15503515811) (lf 15503515811)) (node (lf 125907571876035) (lf 5903624713299868942348) (lf 125907571876035) (lf 125907571876035)) (lf 69826438324303)) (node (node (lf 2214731785) (lf 981894679258415176) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8486484168583169130568) (lf 4228243499) (lf 4228243499)) (node (lf 129207314800843) (lf 7453160227091591118868) (lf 129207314800843) (lf 129207314800843)) (lf 16712130743)) (node (node (lf 83573018345606) (lf 136348771008632) (lf 83573018345606) (lf 83573018345606)) (node (lf 846777897163571348) (lf 9150666049822886068324) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104422856248672278) (lf 7231979443291280621590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244315)) (node (node (lf 4228112407) (lf 131951865233436) (lf 4228112407) (lf 4228112407)) (node (lf 104465551409306) (lf 7305631303900850290696) (lf 104465551409306) (lf 104465551409306)) (node (lf 6912794663) (lf 7305703377987562766374) (lf 6912794663) (lf 6912794663)) (lf 3293515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8855301941074556616748) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 7674593206973476683784) (lf 12819292335) (lf 12819292335)) (node (lf 7584145481) (lf 936849889374634032) (lf 7584145481) (lf 7584145481))) (node (node (lf 221195) (lf 810742494416699403) (lf 221195) (lf 221195)) (node (lf 96768164659336) (lf 128655075131446) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217785703672605851654) (lf 6272586616372495335436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080995317645164718)) (node (node (lf 5570207763) (lf 14630871130) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 1026940568519524438) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 7674638249566820237332) (lf 5302214727) (lf 5302214727)) (lf 17249018049)) (node (node (lf 88520954912905) (lf 119856968712216) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669479) (lf 7231754255613330292744) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489179290) (lf 7305649331493499338784) (lf 122060489179290) (lf 122060489179290)) (lf 3260715))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 11543756844) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197695649) (lf 8781442887394336833544) (lf 141300197695649) (lf 141300197695649)) (node (lf 1630363545428901930) (lf 936859785516154954) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 900818886352863243) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 109964048269376) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 7010501415318493364236) (lf 5436416071) (lf 5436416071)) (lf 1085498367919390896)) (node (node (lf 29139004497941) (lf 16107266160) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174817457) (lf 128657491050586) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297862) (lf 6051252714582900473878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178761)) (node (node (lf 14698111123) (lf 9150638986443679940632) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297269) (lf 5903633718300100444168) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967062734) (lf 936849888300892192) (lf 14967062734) (lf 14967062734)) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 12080300084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161584323) (lf 7674728314962298044424) (lf 14161584323) (lf 14161584323)) (lf 16175177957)) (node (node (lf 1695889) (lf 1035927979182309430) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 9150611986836148224064) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 7453340366678639755276) (lf 936859236700815496) (lf 936859236700815496)) (lf 2023543)) (node (node (lf 12147925125) (lf 125353654730852) (lf 12147925125) (lf 12147925125)) (node (lf 1466515) (lf 136354877866086) (lf 1466515) (lf 1466515)) (node (lf 1794259) (lf 7231871356900223533078) (lf 1794259) (lf 1794259)) (lf 3195157)) (node (node (lf 720662262378037388) (lf 8486403079600620503068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819341483) (lf 7231817306008113594376) (lf 12819341483) (lf 12819341483)) (node (lf 6778806309) (lf 828759099465662500) (lf 6778806309) (lf 6778806309)) (lf 3178821))) (node (node (node (lf 1122313) (lf 1035911486239457304) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 7379562420672666271798) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646789) (lf 6493920523659648335884) (lf 1646789) (lf 1646789)) (lf 110621361578709332567834670)) (node (node (lf 5436088337) (lf 1035937874786959432) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 128656283091016) (lf 7449600047) (lf 7449600047)) (node (lf 15906513099) (lf 6272586620770541846548) (lf 15906513099) (lf 15906513099)) (lf 25233924214)) (node (node (lf 1253401) (lf 8855139800492854706200) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9150666050922397696102) (lf 1499191) (lf 1499191)) (node (lf 1646745) (lf 7674737329858134196246) (lf 1646745) (lf 1646745)) (lf 3440925)) (node (node (lf 18143888220177) (lf 8855464061865049227292) (lf 18143888220177) (lf 18143888220177)) (node (lf 1548445) (lf 8781370829800298774536) (lf 1548445) (lf 1548445)) (node (lf 131407143526567) (lf 1071957877524906022) (lf 131407143526567) (lf 131407143526567)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 10625612834976808763408) (lf 9150666010240467468316) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685058205) (lf 7231862342004387381256) (lf 12685058205) (lf 12685058205)) (node (lf 135805189808295) (lf 8191246172719034187814) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9740205143286557491204) (lf 83572212875288) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 8412616117599299239990) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 7453151215494289850380) (lf 125907571875973) (lf 125907571875973)) (lf 132507192090855)) (node (node (lf 14026940557) (lf 704523) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8855464086054305038408) (lf 11745452199) (lf 11745452199)) (node (lf 14027366541) (lf 7453178241490100633620) (lf 14027366541) (lf 14027366541)) (lf 2105581)) (node (node (lf 1261025489527685140) (lf 8043600154838469885976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512784544503578662) (lf 1117024657439916144) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087635) (lf 7010483408616565243930) (lf 6376087635) (lf 6376087635)) (lf 3195173))) (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 900814491930394668) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028256) (lf 7010528434717234380808) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121098313) (lf 882809992917844030) (lf 8121098313) (lf 8121098313))) (node (node (lf 1400971) (lf 94567328825388) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 8855464076158700388406) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127007486189767) (lf 7453178237092054122508) (lf 127007486189767) (lf 127007486189767)) (lf 62129856716849)) (node (node (lf 12013707411) (lf 1117012563684425818) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 16643981398) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449862223) (lf 999900282278887444) (lf 7449862223) (lf 7449862223)) (lf 3195139)) (node (node (lf 10805780617) (lf 125354526933016) (lf 10805780617) (lf 10805780617)) (node (lf 135802505322647) (lf 5534689829625983565832) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 7674593220167616217120) (lf 1826911) (lf 1826911)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 7379517383576880857140) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595480224) (lf 936849886690279432) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407411765419) (lf 7674737355146901635140) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139271) (lf 1080962874132037643) (lf 139271) (lf 139271)) (node (lf 1351106279510458404) (lf 119859653066816) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 4899512329) (lf 828755799320117260) (lf 4899512329) (lf 4899512329)) (lf 974899)) (node (node (lf 99516339626131) (lf 1032203) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 8855464095949909688410) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 7453205264187376533526) (lf 14027448521) (lf 14027448521)) (lf 3326217)) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 7231799291609604079624) (lf 16711622839) (lf 16711622839)) (node (lf 15504023779) (lf 8781532972581023940640) (lf 15504023779) (lf 15504023779)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 1105931) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 125356405981236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 1941677)) (node (node (lf 1695919) (lf 900825487919087680) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 9150639008433912496192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291233317385788735498) (lf 8191264172823892541452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8523800679)) (node (node (lf 47832447000599) (lf 126453166358630) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 136355548954736) (lf 169328347742228) (lf 169328347742228)) (node (lf 1728709) (lf 8781415873493153955862) (lf 1728709) (lf 1728709)) (lf 3277079)) (node (node (lf 2214846491) (lf 85770363387932) (lf 2214846491) (lf 2214846491)) (node (lf 12819259547) (lf 6051252706886319079432) (lf 12819259547) (lf 12819259547)) (node (lf 129757741858980) (lf 855785095276511268) (lf 129757741858980) (lf 129757741858980)) (lf 3260743)))) (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (node (lf 106113677861009) (lf 98967589650476) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823350956079) (lf 8781388844198808289288) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108012517094375590) (lf 7305703380186586021930) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13490004101) (lf 10470088732) (lf 13490004101) (lf 13490004101)) (node (lf 12416508041) (lf 1116992771199778870) (lf 12416508041) (lf 12416508041)) (node (lf 15369543813) (lf 5682272791614206427148) (lf 15369543813) (lf 15369543813)) (lf 132507192058031)) (node (node (lf 11879587985) (lf 125353654517846) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 9150620998433449492552) (lf 16040452263) (lf 16040452263)) (node (lf 129755929673868) (lf 7010483405318030360596) (lf 129755929673868) (lf 129755929673868)) (lf 69826438225983)) (node (node (lf 84122774184073) (lf 109961363914776) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091763) (lf 5903588682303826657288) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 909828290133966874) (lf 52232909840411) (lf 52232909840411)) (lf 3227943))) (node (node (node (lf 1597575) (lf 3260783) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 8412697176895033917484) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 8191120055436793167880) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621361844068073544) (lf 936856486981271620) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 80999653353768227677749252) (lf 1080958476085461003) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 1035927978309894198) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035937878814244998) (lf 828750301761896460) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 141303419363537)) (node (node (lf 14161207443) (lf 15301959780) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 1117019159478976598) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 7674737328758622568468) (lf 16040730831) (lf 16040730831)) (lf 3293443)) (node (node (lf 10404098780955983101962) (lf 136349643374616) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651925142) (lf 828743704423596040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418591) (lf 8781415878990712094752) (lf 69825364418591) (lf 69825364418591)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 105565196386356) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 7305766411889671651336) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458493610) (lf 8191264204709729747014) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385055) (lf 900819990092513334) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 125357211287616) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 7010555458514021908492) (lf 14027399367) (lf 14027399367)) (lf 2023651)) (node (node (lf 99516339658901) (lf 1053967664244621323) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482931) (lf 126459138850916) (lf 1482931) (lf 1482931)) (node (lf 16174948497) (lf 6272631657866327261206) (lf 16174948497) (lf 16174948497)) (lf 3162383)) (node (node (lf 1946329101) (lf 7379517370382741323804) (lf 1946329101) (lf 1946329101)) (node (lf 136902151184565) (lf 8191029983444245594120) (lf 136902151184565) (lf 136902151184565)) (node (lf 15772475619) (lf 7674755349754201849888) (lf 15772475619) (lf 15772475619)) (lf 3350935))) (node (node (node (lf 188423) (lf 864774700667502616) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 136351522422836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940559313576148996) (lf 8191291192222633558024) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 69826572574823)) (node (node (lf 2214731789) (lf 1035933476740448320) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1080973869248593992) (lf 4228259887) (lf 4228259887)) (node (lf 14698504387) (lf 6272568606372032331796) (lf 14698504387) (lf 14698504387)) (lf 7986798647)) (node (node (lf 84023517546408279781031942) (lf 1117024657037197323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 9150621013826612281444) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470487) (lf 891813891356016662) (lf 52232641470487) (lf 52232641470487)) (lf 3490073)) (node (node (lf 2080595991) (lf 125354795368476) (lf 2080595991) (lf 2080595991)) (node (lf 104466222563482) (lf 828750301493461000) (lf 104466222563482) (lf 104466222563482)) (node (lf 1892455) (lf 8191237164420267802660) (lf 1892455) (lf 1892455)) (lf 3195211)))) (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 105563922071696) (lf 7379562415175108132908) (lf 105563922071696) (lf 105563922071696)) (node (lf 12953575607) (lf 7231871349203642138632) (lf 12953575607) (lf 12953575607)) (node (lf 8121016421) (lf 7674737340853250474026) (lf 8121016421) (lf 8121016421))) (node (node (lf 7379382255801213173892) (lf 1080949679992307723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416589961) (lf 9150566945342316298294) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 828744804203675660) (lf 56630687899719) (lf 56630687899719)) (lf 1080995317913796782)) (node (node (lf 1204243) (lf 8456421387) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 9150666034429723279432) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465223) (lf 7674566191972782178324) (lf 5436465223) (lf 5436465223)) (lf 1720444884026638398)) (node (node (lf 10805780631) (lf 9150485864056349065240) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 6493884492663606050824) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 7674737332057157451802) (lf 120410684874907) (lf 120410684874907)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 128654404042796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744801) (lf 7305703361494888349704) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076604459) (lf 936857586492899398) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 864790093830291508) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 1080963974583681078) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 7453205258689818394636) (lf 44535120453701) (lf 44535120453701)) (lf 141303419117745)) (node (node (lf 1220629) (lf 15704342539) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 136347898544214) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972615) (lf 5903651740395191353366) (lf 14966972615) (lf 14966972615)) (lf 3514795)) (node (node (lf 10537361555) (lf 9150611964845915668504) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719541) (lf 7674512142180183867400) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827034) (lf 855785095008075808) (lf 1827034) (lf 1827034)) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 8486403092794760036404) (lf 15369412773) (lf 15369412773)) (node (lf 6644392003) (lf 8781505937789120135176) (lf 6644392003) (lf 6644392003)) (node (lf 15906726117) (lf 8781650087062056714310) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187979) (lf 1026920777309929483) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 136352327729216) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 909828289194442764) (lf 114912455598217) (lf 114912455598217)) (lf 1859763)) (node (node (lf 12147957909) (lf 1117018059967332363) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 15301853284) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 6494001593950499291158) (lf 6107619411) (lf 6107619411)) (lf 3293455)) (node (node (lf 86322065875085) (lf 8412580074508629049372) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 6272586614173472079880) (lf 16711688377) (lf 16711688377)) (node (lf 15772442787) (lf 7010528450110397169700) (lf 15772442787) (lf 15772442787)) (lf 3473729))) (node (node (node (lf 1237127) (lf 10200743947) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 8855473082258443518004) (lf 12282355879) (lf 12282355879)) (node (lf 1614019) (lf 6051198665889813790732) (lf 1614019) (lf 1614019)) (lf 69826438324271)) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 8855419050058031251528) (lf 7449468971) (lf 7449468971)) (node (lf 129207314768067) (lf 7674521155976508391444) (lf 129207314768067) (lf 129207314768067)) (lf 16577781943)) (node (node (lf 819738705199775878) (lf 7379400274593406222360) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 828761849185206420) (lf 1080989263351119972) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419007622332438) (lf 8191210135125922136086) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3277083)) (node (node (lf 6375596055) (lf 136349911810076) (lf 6375596055) (lf 6375596055)) (node (lf 1581245) (lf 7453205256490795139080) (lf 1581245) (lf 1581245)) (node (lf 61029808365607) (lf 8781442903887011250214) (lf 61029808365607) (lf 61029808365607)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 8043681230626878980140) (lf 2885984291) (lf 2885984291)) (node (lf 105565935550638) (lf 8191102041038283653128) (lf 105565935550638) (lf 105565935550638)) (node (lf 8121016393) (lf 1071957878195994672) (lf 8121016393) (lf 8121016393))) (node (node (lf 352267) (lf 819749693805658123) (lf 352267) (lf 352267)) (node (lf 101166211170440) (lf 131953610063926) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217821735768226848774) (lf 828747003226963980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1076488969238724782)) (node (node (lf 1812127763) (lf 1026940571136852058) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 15301640278) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989323) (lf 855785094202769428) (lf 6375989323) (lf 6375989323)) (lf 17248952513)) (node (node (lf 101715631349909) (lf 8412697165899917639704) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841255) (lf 7305541231908302716936) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 7674584212968361459744) (lf 120410617757850) (lf 120410617757850)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 855785093397463048) (lf 141300197630113) (lf 141300197630113)) (node (lf 1630361895557480490) (lf 999913478834339920) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10537246853) (lf 12080701492) (lf 10537246853) (lf 10537246853)) (node (lf 26941055131685) (lf 8633977051981774651456) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 7305649320498383061004) (lf 44535120453641) (lf 44535120453641)) (lf 9445818464107209818288)) (node (node (lf 83417800140907063963435012) (lf 16644104312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686353) (lf 131956025983066) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 6125039690877872898070) (lf 1712209) (lf 1712209)) (lf 3211529)) (node (node (lf 981870491076804746) (lf 9150666008041444212760) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953526455) (lf 6124994647185017716744) (lf 12953526455) (lf 12953526455)) (node (lf 7181475939) (lf 999900283084193824) (lf 7181475939) (lf 7181475939)) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 8191237149027105013768) (lf 15235326147) (lf 15235326147)) (lf 1974509)) (node (node (lf 1433739) (lf 1053942375476805643) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 1026926276613275712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 7305793435686459179020) (lf 1663051) (lf 1663051)) (lf 8523817079)) (node (node (lf 6641530511650192507012) (lf 1053968765970890854) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 15436071014) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 7305658333195195957270) (lf 1728707) (lf 1728707)) (lf 3227925)) (node (node (lf 846764701413228692) (lf 8855337961075482624028) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819341467) (lf 7305604282303086018568) (lf 12819341467) (lf 12819341467)) (node (lf 6778560549) (lf 7010555471708161441828) (lf 6778560549) (lf 6778560549)) (lf 3195205))) (node (node (node (lf 40133852209157) (lf 1035911486507892760) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875298467) (lf 8043645207327418089526) (lf 127005875298467) (lf 127005875298467)) (node (lf 15369576645) (lf 828743704692031500) (lf 15369576645) (lf 15369576645)) (lf 110620845065368920025317422)) (node (node (lf 5436219409) (lf 1053952273028038728) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 131954818023496) (lf 11879702699) (lf 11879702699)) (node (lf 14027415693) (lf 828747003763834900) (lf 14027415693) (lf 14027415693)) (lf 141303956299961)) (node (node (lf 18143619768341) (lf 8043555118842196099096) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 1080990362862747750) (lf 34638307680279) (lf 34638307680279)) (node (lf 2039961) (lf 8191246163922941165590) (lf 2039961) (lf 2039961)) (lf 3178785)) (node (node (lf 35736342732825) (lf 1026906485403975708) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559221) (lf 6272631650169745866760) (lf 12953559221) (lf 12953559221)) (node (lf 127008828350631) (lf 7305766428382346068006) (lf 127008828350631) (lf 127008828350631)) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 88521223381137) (lf 1080949680932519964) (lf 88521223381137) (lf 88521223381137)) (node (lf 12684992669) (lf 7305649318299359805448) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846534) (lf 8781559997477323096102) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9740205143287027277830) (lf 810733704162213916) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 8486403093894271664182) (lf 11208532105) (lf 11208532105)) (node (lf 1876165) (lf 7674512144379207122956) (lf 1876165) (lf 1876165)) (lf 132507192090831)) (node (node (lf 10805715081) (lf 1138774) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 9150611991234194735176) (lf 12819226795) (lf 12819226795)) (node (lf 129756332376260) (lf 6125039689778361270292) (lf 129756332376260) (lf 129756332376260)) (lf 2105533)) (node (node (lf 1261025489527685128) (lf 100065759117336) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11437512784544503578646) (lf 5460866824533992112136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087627) (lf 7231844337501482516506) (lf 6376087627) (lf 6376087627)) (lf 3227941))) (node (node (node (lf 1138823) (lf 3506539) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 11543429164) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 7305676339897124077576) (lf 175926222913568) (lf 175926222913568)) (node (lf 1621361844068073572) (lf 936853188446388286) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 1663115) (lf 11543085067) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 9150611981338590085174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486173379) (lf 8191048000041778364428) (lf 127007486173379) (lf 127007486173379)) (lf 7583965233)) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 1032278) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 7674701299961603538964) (lf 14027448523) (lf 14027448523)) (lf 3227907)) (node (node (lf 12416458905) (lf 126454038577176) (lf 12416458905) (lf 12416458905)) (node (lf 135801968320663) (lf 5682263782215928414216) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 8191102054232423186464) (lf 69825364451415) (lf 69825364451415)) (lf 3522861))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 100067638165556) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933327044768) (lf 999900281473581064) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129207851638955) (lf 8781541999571487998020) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 1116991672695062580) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 8412697187890150195264) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436416009) (lf 7010528436916257636364) (lf 5436416009) (lf 5436416009)) (lf 811059)) (node (node (lf 10537312403) (lf 1138814) (lf 10537312403) (lf 10537312403)) (node (lf 3557187619) (lf 9150666044325327929434) (lf 3557187619) (lf 3557187619)) (node (lf 16174948559) (lf 7674566193072293806102) (lf 16174948559) (lf 16174948559)) (lf 3178765)) (node (node (lf 18143888187405) (lf 8855211860285916020764) (lf 18143888187405) (lf 18143888187405)) (node (lf 136901614297241) (lf 7305586267904576503816) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772459235) (lf 7453376406470775062560) (lf 15772459235) (lf 15772459235)) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 702645114081869848) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 126455917625396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235375299) (lf 8781541966586139164680) (lf 15235375299) (lf 15235375299)) (lf 1957999)) (node (node (lf 927837190414745734) (lf 12886007872) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1433647) (lf 9150666030031676768320) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 8781559983183671934988) (lf 13893198019) (lf 13893198019)) (lf 8523800663)) (node (node (lf 47832447049751) (lf 1080992560946429963) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 16107159664) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728661) (lf 7231916392896497319958) (lf 1728661) (lf 1728661)) (lf 3293463)) (node (node (lf 2214846487) (lf 119857237147676) (lf 2214846487) (lf 2214846487)) (node (lf 12819194011) (lf 6125039683181291503624) (lf 12819194011) (lf 12819194011)) (node (lf 125909249589412) (lf 891813892295540772) (lf 125909249589412) (lf 125909249589412)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 864779649611399312) (lf 100067101294636) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 69823350956063) (lf 6272640657369000624136) (lf 69823350956063) (lf 69823350956063)) (node (lf 1108016365720617126) (lf 8781442906086034505770) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10268844169) (lf 10469212171) (lf 10268844169) (lf 10268844169)) (node (lf 12416589989) (lf 119858981978166) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 6051207673089068548108) (lf 1630279) (lf 1630279)) (lf 131407411994831)) (node (node (lf 14027071633) (lf 126453166162006) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 1035937873914544200) (lf 16040583343) (lf 16040583343)) (node (lf 129756332327052) (lf 7231844334202947633172) (lf 129756332327052) (lf 129756332327052)) (lf 1720444884563640414)) (node (node (lf 10268893333) (lf 8412616101106624823320) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 6051162634893771505672) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287405265141786) (lf 936849887898239002) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260711))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 8855419034664868462636) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 8781415865796572561416) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621361844068057160) (lf 999906881764573252) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 9887580933094851559428) (lf 1116987274648551468) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611234467) (lf 8855491097756464660534) (lf 11611234467) (lf 11611234467)) (node (lf 1035941177416278150) (lf 7010483400919983849484) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 141303419363505)) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 1117021358502264918) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 8191246162823429537812) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 85232590831888008332066826) (lf 10201579544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 7231790284410349322248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913148743045081579550) (lf 7231916398394055458848) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260721))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 8855301945472603127860) (lf 11611185285) (lf 11611185285)) (node (lf 5033730115) (lf 7453340364479616499720) (lf 5033730115) (lf 5033730115)) (node (lf 1062978719843958954) (lf 8781560015069509140550) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647199) (lf 100064618528822) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 126456722931776) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 7305703363693911605260) (lf 114912455614601) (lf 114912455614601)) (lf 2023635)) (node (node (lf 10537345173) (lf 1080989262411497483) (lf 10537345173) (lf 10537345173)) (node (lf 12148170915) (lf 128658162139236) (lf 12148170915) (lf 12148170915)) (node (lf 132505178546321) (lf 6493992586751244533782) (lf 132505178546321) (lf 132505178546321)) (lf 3211535)) (node (node (lf 10477894764999764770828) (lf 100066027552796) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12416622745) (lf 5903651732698609958920) (lf 12416622745) (lf 12416622745)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 3375425))) (node (node (node (lf 319495) (lf 900803497686532120) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 12080627764) (lf 11745419427) (lf 11745419427)) (node (lf 13490495683) (lf 5534689831825006821388) (lf 13490495683) (lf 13490495683)) (lf 69826572574767)) (node (node (lf 3288473613) (lf 1116998270033264704) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 109959619199048) (lf 7449485359) (lf 7449485359)) (node (lf 15772246211) (lf 828744804740546580) (lf 15772246211) (lf 15772246211)) (lf 7986667575)) (node (node (lf 100615582834835) (lf 1117024658312331376) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 1035953267077333092) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 936849887629803542) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 4228112411) (lf 126454307012636) (lf 4228112411) (lf 4228112411)) (node (lf 104466222497946) (lf 7010483398720960593928) (lf 104466222497946) (lf 104466222497946)) (node (lf 7449927751) (lf 7674737337554715590692) (lf 7449927751) (lf 7449927751)) (lf 3244363)))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 105563922038928) (lf 105564659515436) (lf 105563922038928) (lf 105563922038928)) (node (lf 12953575599) (lf 7305658325498614562824) (lf 12953575599) (lf 12953575599)) (node (lf 6913040457) (lf 8781541985277836836906) (lf 6913040457) (lf 6913040457))) (node (node (lf 1138699) (lf 1116978478823964700) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 125356540198966) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687883331) (lf 7305586270103599759372) (lf 56630687883331) (lf 56630687883331)) (lf 8855513644349823500462)) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 1080973870188331080) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005711) (lf 7674584206371291693076) (lf 6376005711) (lf 6376005711)) (lf 14093884494345342271550)) (node (node (lf 10268893321) (lf 10201251864) (lf 10268893321) (lf 10268893321)) (node (lf 135802505339063) (lf 828739306377019400) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244874) (lf 6493992592248802672672) (lf 122060489244874) (lf 122060489244874)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 7453277314084833198088) (lf 106115557171361) (lf 106115557171361)) (node (lf 1630363545429098570) (lf 999907981276201030) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10537279629) (lf 900818886352863239) (lf 10537279629) (lf 10537279629)) (node (lf 15771984035) (lf 1116992771602710582) (lf 15771984035) (lf 15771984035)) (node (lf 4899528773) (lf 7674566187574735667212) (lf 4899528773) (lf 4899528773)) (lf 1153054011731837136)) (node (node (lf 29138736029715) (lf 16107233392) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030833297) (lf 125358956118106) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714439) (lf 7010456384819777716246) (lf 16040714439) (lf 16040714439)) (lf 3547567)) (node (node (lf 120407060603027) (lf 8855473066865280729112) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 8191020976244990836744) (lf 12416639157) (lf 12416639157)) (node (lf 14967062734) (lf 882806692772347936) (lf 14967062734) (lf 14967062734)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 8855337974269622157364) (lf 15369281669) (lf 15369281669)) (node (lf 13356277955) (lf 7305793433487435923464) (lf 13356277955) (lf 13356277955)) (lf 1941739)) (node (node (lf 1187975) (lf 1026920779927552054) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 12885934144) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 936849886958714892) (lf 13490495625) (lf 13490495625)) (lf 1728691)) (node (node (lf 10537312389) (lf 1117018061242564708) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 128658296356966) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 828753600967917590) (lf 5839151171) (lf 5839151171)) (lf 3326223)) (node (node (lf 88521223348365) (lf 8855301932278463594524) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622809) (lf 828747002958528520) (lf 16711622809) (lf 16711622809)) (node (lf 8634112179769926238370) (lf 7305676355290286866468) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522881))) (node (node (node (lf 1368199) (lf 1026904286984699928) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 9150620987438333214772) (lf 15503581351) (lf 15503581351)) (node (lf 15369543875) (lf 6124985642184786214924) (lf 15369543875) (lf 15369543875)) (lf 69826438291535)) (node (node (lf 5435957257) (lf 13422911560) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 5903651739295679725588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136356019617974)) (node (node (lf 100065759912070) (lf 85772107743256) (lf 100065759912070) (lf 100065759912070)) (node (lf 846776247694688404) (lf 1117018060370149476) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104422856248573974) (lf 7305793441184017317910) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326235)) (node (node (lf 6375858207) (lf 10470015004) (lf 6375858207) (lf 6375858207)) (node (lf 1548469) (lf 7674566185375712411656) (lf 1548469) (lf 1548469)) (node (lf 61029808136231) (lf 891813892429758502) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 3422855203) (lf 109962706092076) (lf 3422855203) (lf 3422855203)) (node (lf 1581121) (lf 8781397851398063046664) (lf 1581121) (lf 1581121)) (node (lf 8121098341) (lf 7305766433879904206896) (lf 8121098341) (lf 8121098341))) (node (node (lf 614411) (lf 819749699509993516) (lf 614411) (lf 614411)) (node (lf 101166882275464) (lf 136351656640566) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217821735768159698950) (lf 7010456379322219577356) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974385)) (node (node (lf 5570224147) (lf 1035947770391609434) (lf 5570224147) (lf 5570224147)) (node (lf 11216124835161333661712) (lf 15435874390) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449731147) (lf 882806691967041556) (lf 7449731147) (lf 7449731147)) (lf 141303889133760)) (node (node (lf 101715094446217) (lf 8486484142194890063896) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 7453115184498247565320) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 8781388857392947822624) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375405))) (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 9150620983040286703660) (lf 55528894275589) (lf 55528894275589)) (node (lf 7121298999747529801888) (lf 882806691161735176) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307900137643) (lf 1071978769453793374) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11610988677) (lf 12080734260) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131661) (lf 9150485886046581620800) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528713) (lf 7674584201973245181964) (lf 4899528713) (lf 4899528713)) (lf 1153054011731607728)) (node (node (lf 10182728842672787832836) (lf 16643981323) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607889) (lf 136354072559706) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843434569) (lf 828750302432985110) (lf 62127843434569) (lf 62127843434569)) (lf 3227913)) (node (node (lf 1286173) (lf 1116976278928293912) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 6272568599774962565128) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778806307) (lf 1071957877122252832) (lf 6778806307) (lf 6778806307)) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199971) (lf 8412697181293080428596) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 8781532959386884407304) (lf 13624729795) (lf 13624729795)) (lf 16175177901)) (node (node (lf 1695883) (lf 1080963973643681803) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 8855473088855513284672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175256455500754599946) (lf 7453376395475658784780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147495)) (node (node (lf 1237015) (lf 1080990363735162982) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 131957099724906) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728659) (lf 7674593214670058078230) (lf 1728659) (lf 1728659)) (lf 3162391)) (node (node (lf 846764701413228684) (lf 900805695837372444) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685041819) (lf 7453178234893030866952) (lf 12685041819) (lf 12685041819)) (node (lf 1603336999258325028) (lf 7305703376888051138596) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162439))) (node (node (node (lf 9739988966106397196292) (lf 1080947482513244184) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495621) (lf 7010429357724455305228) (lf 13490495621) (lf 13490495621)) (lf 110621361578709332567638062)) (node (node (lf 9731940489) (lf 1117002668079775816) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (node (lf 13624713357) (lf 7010456383720266088468) (lf 13624713357) (lf 13624713357)) (lf 16712130745)) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 1117019159881777254) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711753881) (lf 8781650060673777647638) (lf 16711753881) (lf 16711753881)) (lf 3211553)) (node (node (lf 35736342700049) (lf 8855473069064303984668) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559213) (lf 6493992579054663139336) (lf 12953559213) (lf 12953559213)) (node (lf 135805726941383) (lf 7305793449980110340134) (lf 135805726941383) (lf 135805726941383)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 7379508371979579588652) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 7674584199774221926408) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 8781650069469870669862) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731907717) (lf 819740903416971292) (lf 9731907717) (lf 9731907717)) (node (lf 12416589991) (lf 8855337975369133785142) (lf 12416589991) (lf 12416589991)) (node (lf 1613957) (lf 8191020978444014092300) (lf 1613957) (lf 1613957)) (lf 132507192090799)) (node (node (lf 11879456905) (lf 125353386082390) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8634112164368642523208) (lf 16040452267) (lf 16040452267)) (node (lf 114362766885004) (lf 6272613642368306118676) (lf 114362766885004) (lf 114362766885004)) (lf 1941693)) (node (node (lf 1261025489527668744) (lf 105563317338136) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11437512780695877238806) (lf 5534653800828964536328) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586635) (lf 7305631313796454940698) (lf 6107586635) (lf 6107586635)) (lf 3162407))) (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1080958476085805100) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 7453250292487068925960) (lf 106115691421881) (lf 106115691421881)) (node (lf 1621357445350457416) (lf 999903583229689918) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 1155085) (lf 1035922481624170540) (lf 1155085) (lf 1155085)) (node (lf 10994736874783047434250) (lf 1026920779055136822) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 927851487757353094) (lf 8781343810401557757964) (lf 927851487757353094) (lf 927851487757353094)) (lf 1657386792661942320)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 1080989262411497558) (lf 16174686383) (lf 16174686383)) (node (lf 14027448519) (lf 7305793440084505690132) (lf 14027448519) (lf 14027448519)) (lf 3252619)) (node (node (lf 12416393353) (lf 128653061865496) (lf 12416393353) (lf 12416393353)) (node (lf 7010591510958326464662) (lf 5903624711100845686792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451407) (lf 8781397864592202580000) (lf 69825364451407) (lf 69825364451407)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 9150404814656219037748) (lf 15369281699) (lf 15369281699)) (node (lf 9445602263833815416992) (lf 1071957875511640072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071986469458690250) (lf 7674755369545411149892) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385041) (lf 1116991672963498036) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 8855419045659984740416) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614661) (lf 7305676342096147333132) (lf 114912455614661) (lf 114912455614661)) (lf 679987)) (node (node (lf 12147925139) (lf 1035953267681312868) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 1080983765792981082) (lf 3557187603) (lf 3557187603)) (node (lf 16174948553) (lf 8191075027137100775446) (lf 16174948553) (lf 16174948553)) (lf 3195149)) (node (node (lf 2214830101) (lf 98966515908636) (lf 2214830101) (lf 2214830101)) (node (lf 12953526453) (lf 7453160220494521352200) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 7674737335355692335136) (lf 15369789635) (lf 15369789635)) (lf 3244351))) (node (node (node (lf 1105927) (lf 774702708119928856) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 128654940913716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8338874188302428700867) (lf 7674755336560062316552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 62129856929895)) (node (node (lf 1187857) (lf 12885426187) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 13422477384) (lf 3288719403) (lf 3288719403)) (node (lf 14698537163) (lf 5682272796012252938260) (lf 14698537163) (lf 14698537163)) (lf 8523800631)) (node (node (lf 84022336846697872777953286) (lf 1117021359777448042) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 16644030584) (lf 99517816152213) (lf 99517816152213)) (node (lf 1613973) (lf 855785094336987158) (lf 1613973) (lf 1613973)) (lf 3326231)) (node (node (lf 4228128799) (lf 8486484144393913319452) (lf 4228128799) (lf 4228128799)) (node (lf 12013887643) (lf 6272613635771236352008) (lf 12013887643) (lf 12013887643)) (node (lf 1062975421309026468) (lf 999900283352629284) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342663)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 88521156264080) (lf 8855256905078282829868) (lf 88521156264080) (lf 88521156264080)) (node (lf 11732417495893667069982) (lf 828753600028393480) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076870067985174806694) (lf 909828291207708714) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13490069641) (lf 1026906483658555403) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 8412697182392592056374) (lf 11879620745) (lf 11879620745)) (node (lf 47833655337027) (lf 6272568601973985820684) (lf 47833655337027) (lf 47833655337027)) (lf 131407411994799)) (node (node (lf 14027202705) (lf 131950455947350) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 8855491107652069310536) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 7305631310497920057364) (lf 1695823) (lf 1695823)) (lf 1720444884563640382)) (node (node (lf 88520954929289) (lf 8486403077401597247512) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 6124949611188743929864) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 8191210137324945391642) (lf 122610245066955) (lf 122610245066955)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3309935) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744825) (lf 828759097586614280) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925227) (lf 1071964475802632260) (lf 1925227) (lf 1925227))) (node (node (lf 9887652990688889487364) (lf 1116987274916986924) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15772000427) (lf 9150639002936354357302) (lf 15772000427) (lf 15772000427)) (node (lf 1035941177349128326) (lf 7231844329804901122060) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507191877809)) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 1117024657037197398) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 8191291198819703324692) (lf 14966972619) (lf 14966972619)) (lf 3449251)) (node (node (lf 10404368998033204142090) (lf 8486529178191163850776) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9076653869361651826838) (lf 7305577260705321746440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357382577569822) (lf 7305703374689027883040) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 109963242962996) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 7674701293364533772296) (lf 5033746499) (lf 5033746499)) (node (lf 1071985919098699946) (lf 8191291226307494019142) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647215) (lf 12214919222) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 128655746220096) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512009) (lf 8781442889593360089100) (lf 13490512009) (lf 13490512009)) (lf 2023603)) (node (node (lf 99516071190661) (lf 1080989264223535204) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 131956697071716) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360086160) (lf 7010501420816051503126) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3244303)) (node (node (lf 88521223397525) (lf 8855256896282189807644) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 6051225685288554807304) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 6494019616045590200356) (lf 15504007331) (lf 15504007331)) (lf 3408193))) (node (node (node (lf 581639) (lf 83571944112152) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 8486529193584326639668) (lf 12282290339) (lf 12282290339)) (node (lf 13490495683) (lf 5682263784414951669772) (lf 13490495683) (lf 13490495683)) (lf 69826438324327)) (node (node (lf 5435957261) (lf 109960223178824) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (node (lf 15772377291) (lf 7305586274501646270484) (lf 15772377291) (lf 15772377291)) (lf 16712130791)) (node (node (lf 819738705199775878) (lf 131949851967499) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 846777897163571364) (lf 9150639028225121796196) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12618104422856248672326) (lf 999900282413105174) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195163)) (node (node (lf 6375596059) (lf 128653330300956) (lf 6375596059) (lf 6375596059)) (node (lf 103366039781530) (lf 7231844327605877866504) (lf 103366039781530) (lf 103366039781530)) (node (lf 7449927719) (lf 8191246171619522560036) (lf 7449927719) (lf 7449927719)) (lf 3260747)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 8412580083304722071596) (lf 1335331) (lf 1335331)) (node (lf 106115691372719) (lf 7453232278088559411208) (lf 106115691372719) (lf 106115691372719)) (node (lf 8121098343) (lf 8781559999676346351658) (lf 8121098343) (lf 8121098343))) (node (node (lf 106507) (lf 85771236130844) (lf 106507) (lf 106507)) (node (lf 101166882275492) (lf 126456051843126) (lf 101166882275492) (lf 101166882275492)) (node (lf 98530627489893313900199942) (lf 8781325796003048243212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1080995317913600174)) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 14630469718) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 7674593213570546450452) (lf 7449747535) (lf 7449747535)) (lf 17249018097)) (node (node (lf 12416393367) (lf 83571340132376) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 7010393326728413020168) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244826) (lf 828752502127362080) (lf 122060489244826) (lf 122060489244826)) (lf 3244331))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 136350985551916) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115288670369) (lf 7674638242969750470664) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098538) (lf 1071965575314260038) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11611021453) (lf 900818890580885556) (lf 11611021453) (lf 11611021453)) (node (lf 8633859947400709554314) (lf 8043681241621995257920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 828752500785184780) (lf 40136939708425) (lf 40136939708425)) (lf 1153054011731837104)) (node (node (lf 29139004465171) (lf 16107044875) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 126458467762266) (lf 12953460881) (lf 12953460881)) (node (lf 16040845519) (lf 8191048005539336503318) (lf 16040845519) (lf 16040845519)) (lf 3383707)) (node (node (lf 14698127515) (lf 9150620972045170425880) (lf 14698127515) (lf 14698127515)) (node (lf 101717107974297) (lf 5682272789415183171592) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827022) (lf 891813892027105312) (lf 1827022) (lf 1827022)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 900818889976905780) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624713411) (lf 7453367386077380771848) (lf 13624713411) (lf 13624713411)) (lf 15906726061)) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 130303739076749) (lf 8855464081656258527296) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399305) (lf 999900281742016524) (lf 14027399305) (lf 14027399305)) (lf 135255098540210)) (node (node (lf 12147990677) (lf 125352782102539) (lf 12147990677) (lf 12147990677)) (node (lf 1466531) (lf 131956831289446) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 7010510428015306260502) (lf 6107586627) (lf 6107586627)) (lf 3178773)) (node (node (lf 103914654638221) (lf 109961632350236) (lf 103914654638221) (lf 103914654638221)) (node (lf 9150449853405433594008) (lf 7010456377123196321800) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 7674611236765148987428) (lf 1876069) (lf 1876069)) (lf 3547567))) (node (node (node (lf 1630343) (lf 1026904287253135384) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 9150666023434607001652) (lf 15503646887) (lf 15503646887)) (node (lf 15369543875) (lf 6272559594774731063308) (lf 15369543875) (lf 15369543875)) (lf 69826438291503)) (node (node (lf 3288604689) (lf 1026930675532202056) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 14027415749) (lf 6125012668180596998164) (lf 14027415749) (lf 14027415749)) (lf 2039929)) (node (node (lf 100065692762246) (lf 8412417942723020161048) (lf 100065692762246) (lf 100065692762246)) (node (lf 846777897163456660) (lf 9150639029324633423974) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 2040009) (lf 8781532967083465801750) (lf 2040009) (lf 2040009)) (lf 3391773)) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 1548461) (lf 8191075019440519381000) (lf 1548461) (lf 1548461)) (node (lf 131407143526599) (lf 999900283486847014) (lf 131407143526599) (lf 131407143526599)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 8486403088396713525292) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 6494019600652427411464) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584129097) (lf 7674737344151785357360) (lf 7584129097) (lf 7584129097))) (node (node (lf 1155211) (lf 864785690750451723) (lf 1155211) (lf 1155211)) (node (lf 101166882259080) (lf 12214845494) (lf 101166882259080) (lf 101166882259080)) (node (lf 113812943986883) (lf 7231817308207136849932) (lf 113812943986883) (lf 113812943986883)) (lf 7584211025)) (node (node (lf 10134659219) (lf 1053962168901124186) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 15704342614) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 891813891221798932) (lf 6375989319) (lf 6375989319)) (lf 3162371)) (node (node (lf 10268876937) (lf 8634058094784834912280) (lf 10268876937) (lf 10268876937)) (node (lf 105015642742935) (lf 7674476113383164837896) (lf 105015642742935) (lf 105015642742935)) (node (lf 745501) (lf 7305658338692754096160) (lf 745501) (lf 745501)) (lf 3391789))) (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 9150666019036560490540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9445602264933595545776) (lf 891813890416492552) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407411962059) (lf 7674737351848366751806) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11611119757) (lf 1026919677798285323) (lf 11611119757) (lf 11611119757)) (node (lf 24741897609229) (lf 900825487046672448) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 7305658327697637818380) (lf 5436416069) (lf 5436416069)) (lf 1153054011597390000)) (node (node (lf 86321931657363) (lf 16644137080) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320592) (lf 14630764634) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12396716465226540187664) (lf 7010483406417541988374) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260681)) (node (node (lf 18143888236565) (lf 7379472334386467536924) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 828744803935240200) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 7305766425083811184672) (lf 7181492323) (lf 7181492323)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 56628540137507) (lf 8486484157588052852788) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161600707) (lf 7453376393276635529224) (lf 14161600707) (lf 14161600707)) (lf 1941733)) (node (node (lf 1433735) (lf 1116992772475125814) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 9150620994035402981440) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12175328513094792527882) (lf 7674737324360576057356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147479)) (node (node (lf 30238650343447) (lf 1117019160485757030) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 136355146301546) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 8191102048734865047574) (lf 14698569923) (lf 14698569923)) (lf 3211543)) (node (node (lf 846763051944411276) (lf 10469687324) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684976283) (lf 7674539163777948139528) (lf 12684976283) (lf 12684976283)) (node (lf 125909316706469) (lf 7674638258362913259556) (lf 125909316706469) (lf 125909316706469)) (lf 3211591))) (node (node (node (lf 79791760533807327459983364) (lf 1116976279532273688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 8855301946572114755638) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369576645) (lf 7231790286609372577804) (lf 15369576645) (lf 15369576645)) (lf 110621361578709332299202606)) (node (node (lf 10805715085) (lf 109959619084299) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 13422805064) (lf 12819243183) (lf 12819243183)) (node (lf 15906463885) (lf 7231817312605183361044) (lf 15906463885) (lf 15906463885)) (lf 17249018041)) (node (node (lf 18143619768329) (lf 8855211858086892765208) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 9150666053121420951658) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644636824) (lf 6272613645666841002010) (lf 16644636824) (lf 16644636824)) (lf 3244321)) (node (node (lf 87045020344130017658339344) (lf 9150620974244193681436) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953559197) (lf 828752500516749320) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941351) (lf 7453376409769309945894) (lf 135805726941351) (lf 135805726941351)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p31672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2840dd44ab80ee12aa256c07709593a1622e8e849cf7015c73d4e5580ea39527c8c65f0e113b9603981891dc93e3e04c8117037e06aa7c6c5d100713c5e01f80f31e2e1d6639d88510eb204f27c5c2c70f721e8e41a87a2831f03cc78b416f80e6063c0b74f8988023e1e33182da996732cc0e081bf190532ce65981c31a213e1617580f7083e0c5a77fc12907e11dce04d81ed0ee606aa3caceff0f293cb60f6806d06fe3cb2257c077095d1f263b087c68ee71dcc153479987ee0fb23b9c7990ee5111640687c8887b1114382843c8fe71f2c3f9478f8a8e14123b6c84f0ed91cae00c872b0f1d3e0e08a817b02cd3e060508f769e473c8c1534e6f80ae39ba7bfc3070d35099603682648ea306642b440d18ea203427bec6a50a7d3c460758f109ef7043c7bcc52701c93dde0878f758a520392779cef3015d3dce19280e49ee30c9c0724f4b81363c723a5c0d11e961d2a7b7c7dd0e713db63b787de9df30f041d4474d889e034477c874c9e9b113c7a64ef79dee034276ac2ef1da93dae0878f669ed31f7c3f5c8510fd53d9e05182fb01c93d9603480d10e96213c39c8081000e3b5a19ac33501c93d7e085820e9df321443f584dc8fc3034477c81688e9f03443a5874f109e210439c87e11ebe125a27ac0a509e93d8e03a82fd01c93d760f680991eb93d86351853e9ebf00240404ee386fe3b8a7aec11b06fe3c727adc73d0f2d3d6607985191e8d3d562888069089e3d527abc0691eab12ec24c4f5381e6147c2f88f468eab1d5406844118e1610427a8c0d10e96213c39c80809e9f01a40bf81689e9b18cc2714f4b909e1fd429f4f498e7a1fe27a3c4bd0e4f01a43934f458e96034276bced704c920e642988390d913d0e02f836d0342056a79fc0691e7d3d0639e87aa810b01a40424f3f808201f279ec17f01e20ba47714f3b883e0c6a771c0691e0620343c782630026001c7714f0380d21d043b28f029def3bdc1344ee78032034477387228f3720343cd4f3986021a6a79bc0e30a9d05c603981709e6b088c16f47e78f961f9a779cef301a13cce3a680d09dd3034477481aa9e630c0435a4f2f9e561092796c11b02cd0a8e04d82a29e2b159c26c4799905a1e62169c09f02020b4c78a4f2b908e1f42395c80d0e5520164298804908f212442347538ea6034242fc8031022217a794c17b06bd3b2e765835c83ab111c07f81d49e4f14ac0724f258a6e16d2396c0fd0e593c8e0688ee70f291e4e42787929e43107418d4f1f843e17d4135478b90821e2a39ec8410e793c5e0368f169e3b01ac0688ef902d53c6e04b82c1015d3c663ca8eff0631066602981989e2f00fc03e474790a21d1a3d3c7a706313c5602d80c09e2721443ca4ef79dee1e2a784c06d1e113c460f181c101a202b4779c74b109e1d123c3c0ed05820c62396c09f00a20302390c7870f1e1c8439687390fca3bca787c74f01a11c9e068874b0e9e1c8439387390fc23bce77980809e1b21043f04f0b8f1e20343f24f09843e0992783c44f0ada1272782c10d04293c0e03e800502cd3c063a38eff90a21ea277ec0a51df714940724ef59dea03423b0c8410ec13be63b08ef790821d3a77ac7511d12059a3d7c72d0f5d3bce0048498906711d42f041d5813e0754419475d909e1d72778c06b008203c40bf8ed380fa034476987389ddf20b43b94edf9dbe1e1a776c1eb02cd3bae42787868edf21443b747dd909e1f72774c76f1dcf21443a6477b8ef60802772c11f02dd1d8e3b1882d0f193b8e0b3807d1dc31d7476fc84f0e713b7642887589d0702947414edb8e5a1e3a76cc859103f214c40f4ed78f1e034439687529dab087c13147a781a21e9c769c84f0e9520ce02c80c08f8b0f0c38047318e6220ca39ac4850bc108b639a87c4845708ac11686d690ab1b6c76787378e6e2152768c0b50a193b3e36d87109d9b1be41af8ecb908a1ed642987b48e6f1cdc42186f89d931ba4249856e9d8f0d241b84ec582660d7a761c7170e013b0636d86f89d7f089401c4ebd8dce1c423e6c7cd0f7f215c3df4ebb81c616da75bc0e308351ede1fa8eb68e5f1edc211872f0fa13ae642a88570f653ade1e68eb29d6b0d0c1af4eb38696054c1b84eb182c60e1241dc83b0d911dae097812d0dad1cce399876a9d5f1cbc3e183848fff215c3ff4ead87d60fb41ab82b69d573aa436b433d90921eda194c33d06520392754c033006a1752753c231060e0ada752c6ed1d47058c2b84ea186060ada74fc65509de141274ec6e708120e0a74dc3eb07de028c1118305056d3a661b3812302b53a5e052852d08ba13d274ac11f02b53a4e18c8e918f0e213c3d34e8f87ee0fba746c0d9041d129e03b84a6833301c4082819901253a2e3f18e89905a1d8a743c3f506960dba113c0dd01c200e2112c225044e1b5a742c0770a5a129a741c52f09e93a06038810d0346135c0494e7f8d6a1afc1808e7d8a6e039273dc10500e2068c26a80929cf303541094e778a52153a73ac10b067d39ce29485b49ce3149c03b84c708aa12a2737c0710212134c04944cd8a4e13342534e6d880a1c22409c853102539ae33187089cd301840f04e678c023952732c70f1cc7210c730c85710a9397e36f86f89cbb04bc0dd4e5b8dc21be272cc55b0aba00e272bc6f90d860d7272ac229060609fa161c3150585) (ReplayFast.packedGroup 6 0x42e62e690b78de61b5a85ac0d901ae1a5a859c33107fa198c858c0b705bd1e5617383170f2a0a8a857c5210bda1262780c2c1015e3c0418c50ad824e05da855c5330959420e2969082a1530d242018370a14f18dc852c40705420fa2851c41306a20fa22d3c5a70ce21c32850c0bf03c1427e1958446a13b0f3c1b8509b82960dc284cc24b06dd0f260a983c906e1425e38c8708a12b19a43875093836e42462ac908f8b2e42362cd908b8a5e16da844c3050835421e38b8fcea10b1944384508388ba12a2840c815104141fe38b8708a0fb1b142ee507b8cb21afa83cc8451d8141de1fc8708a0eb0d2c1f750738b4a1632838c5590ad141be1e48376a0db1c6c19c86b6a0d70d0c2048384a0d30d241b9506787f60dc23cec81d0f3941960db906389de166a830c4850bcd417e1578e8e8c7319a431c505d8b8a191a82dc40707d541662778594a0af06dc2cb50558e0e1c1435a50538e360ce42235051908a1be2827c71b0e114126824835ea09b05542b4504b8b92171c01c50498d861be219ac5590b290c8e19183349e573cac211504782ae0dd2822c3150589410e331904187ee1c2281fc2af0c9140f615783e8a077088c15b5039813a026c8185037908e208281ac32b087d40ce42386f8a06316ec31d502f80da1f947868edb1e1e003c1324d8f813a14744084d7388aa13242534d379a6e07ac6b94d379a6e34d40f98d8e9a6f07c40f681f51a6d35ce0f781ed1ae540b622784bd205712647b7cf6f010140a60868f74a04f01ac2b6883b1d1605aa812c2eb083e103a811c04301e640862618080a03f172c323501d85d6107c3a98445081d406e02184b7093240667b7807e82df049c0b750178cc6142a80ac0d901ae3e74809c5cb0d2d404634f85ed0cf5403e36b82250072171c12c500d83e20dfc0b3500b88aa3eea7e0c6531f810a9615d821b05491cae3958264a01302fc0ee5007808202027c6c5d31f1940162fb85fd0dad400e2ac859aa003175436b4f079e0e3c227ffc2ff067d3ff6230845f0dad3ba604d82f11dd13c8e04d82f11e453fee23c85049ff33b7c1324f2d86fe3cb43b182629fef069410a4ff58a4e12a27f9c2191e7e3fc676f82629fdf0d241b74fed899e024a7f5c533095d3fa622a8fb69fcf064410646ad8cb61ab43844fe58caa19327f1c5c50bc13f4e20d83f91fa53f8603980e49fbf1acc35887089fbb16040d84fdb823606aa7ecc1ed03553f5e1bc841a9fab106c7e9c35107dd3f4617f8f769f9f196c3844fcd8d321a5c7e5c5cb0c993f2634280e48efb080405687470ef93f1e29b8f9c9f8b0e8c1ce86d69f870ba42f786a10cf539f61868e7c9f8317143264fbf8b96182a7dec6510c993eee29984a69f7317c466e4fb78a4e129a7dac35d0f6a1f3c2104fb382d23a2400c4fb18b3616e27d7c009092d3a4e17485ef0d423a4c1324fad8ada05aa3bdc8110ef53eae01982588287050c12280389f5311542574fa788963b9a7d2c5eb095d3e8e11282589f431cf40404f9f8e521eca7cec30d0d313c2e2f88f0b1e113e6e2898dc49f33047c0b94f97861a0b7629a80e485b30b7438382d89e33151c35f42a585ce3c641524f838f161fe277bc6550e112026019812906e209623fbcef70fed200e40188089ddb1d747764f7b8e7a01f27aecf5b00f91d6601f875900f93d6632b82de8eb71d6c09e4f57821a083a7a9c7d508453d3e22d84590dad3d3603e8ee11dd93d16186841a9e7b1efc3d94f3b8e9202b21d7c17f1dd90e9e1d386cf075d3c2e78584989e3f0de410f8ed51e0f1e2477bcf13054d3bce04b8ef29daf01b476b4ef180da3bda42bc09d1eb1214e1748f528e4301bc390485183ca3bc23b9c2f10ee5213e28a854090930bac79d4841813a3d3241fc2f51eb920f60378f1e9077146c783483783ca3e0a41ac0771ef520c60f28f4e905f079479e482d8a263d5a040c069010101f6034807c810701a4041407f80d201fa0d5c0990355098e0368262815f025c05742a581360a920d6c099035906c604c81b0893301bc24c40ab812e02aa26fc09d09bd125e0378496893b01bc24e449b80de126a0d7c099035d099e036826684d701b4135426980da09a20b5c06b02d505a6035816882cf01ac0b344dd813a1372270c09d09c102b604b80ac854f026c15344e3813a138a414c8491075200642488008f8721243e14815909220523cfc8530f3d1dde42987768e4b2104392478590821e123adc8410eb520464278f448e3f213c38f47e9909e20a23ebc84f0fd11f563eb87d48f7b1f5c3de47a58fae1e92403c811100d200e4088802904720d44114817906a205a394c8570e51207642b881c8f971f2c418481b8f96206a407c7cb101d1ff63e587fc901b20344174819901a20622d0c82d0b41202e416880a8f0320b43c0472390a21c8a3edc8510fb51e0e42887828d9320fc3644809907a1b22394c8370d91168640485a080331ca400c47258e4a0062391c72300311c7e38f80189f2b07b4178840e9dab01b476a4eed823601ac7764f9386da017c0cd815a9f1f078c7c74eb387ea3aca753c0a31d4d3a860518ea09d33017c74c44cd80ee1332733c0751ccd09fe03a827e856f028c15b44a980ee12a20bac07302e905de0398176812701c404940c1813e03020b9c07302e539760508e5c8377)) (q (ReplayFast.packedGroup 6 0x1c403b856723762eaa8f0cbab1a3e12ec69051df81e60ba440887e10e72001403e51dd87aa24ea8edc21f1dad476617790bca3af0bbc78451c983e23b8a8d0c1b706a20faa696d1a11a5946e625a8c3ca2ff21143da8eb49a5b34b425e807122fe2ed24afc5f1128e257a8d0c8cb237212c403b80712342472461f51a1a342068403891b9096a159c61e51d58336413a8e9c5c30bc5251e30d8621128d47460388298a39f12d462c4f1181323c428e6cd8f0e71472e3f58788a3830bd477151b9a38246e425888cb239306842bf51c78d561c228e2c71b2265413e7fb917b209d470e8bd904f0429470625e8d2ca37f1ed41b14d2d81c201dc2db8d2c8c1b188443a46098c1a1b2c3044ff781aa3fda8dec1a522f546e603b91b9237712f468f4d699ad205fc6da51b980ee159c8dbc4c3097a38a28dac4b71c5546ce008849ca3633f7c14e51af898a30fa3adc1c50eb546b68d68d87038632c28d6c1c5037e32828d5c75d02cd46a603b80731a8205f468751a78db61c328d2c4ef0c8d468e2c885b4a34312c4465857ea33f198c05f850ca1e308648aa474d813a1d327b4cf6909b90dae384836b07f2056a4a8c1eb21e1231606f8427083522b645688c5047625428cec37f1de92e9e5c48ba7170a07045d24b8997122e2c0e18bcc971307140df8b88a3371c6c32d91328eb71d6c0565199a31a30fa8c4c07700e212e461f48cb91964622815c017000e40aa8cbc5b717ed46262bb88f29197232c07085b72311465603b807300e212e45e2519380ee01c425c8bf0a32319642f0517780e601c48bb518f86960dc28c6c4bb098238a28c5c6f1077e447a8c4c07700e212e42628c62a30f12ec71a42619e7e1ce413088109f6b0d0c7da501b8896406a8c2cf9f06b9460e7a08318a303101c1d8517f81c216da809c60b20261832465c0e10b6e232a8bbcd3d22ee2eac039807122fb05ec5df517780e634f40388bea9a7b34f40bf818119d934f6684817d1a7945d6135876302d545be5e4817b176523be0be8d6c919745bc0bc80d522ee45cc8b7857722ee23bc37f8071119631ac8b8d1790e1123be0bc807700e245ec4658c6322e2159c62d84b511e5232e8ba807702fe372425e88ef02c60f0c46551778aee45bc0bc80e101aa01cc71d854f22f21c5c384917b22ee35bc0bf8dbaa2f7035410a83ff041d45e607080d50cb6153a8bbc071188945d603b80731af612f4479517180e601c45e5917117ed45ce1e98214a2e305ec5da4e07988a35bc0be8d229c0745c470185ed1c0d45c62f885ef1ca545be2bd8870a2db0d441d6516b88123af48b4c42122cf1f5443050a1880a42828b2c7b506bd458e0bf818119e545861fa8708a2bf01d403983490759457603b807522b7170c30548038dd2200c76451598c660a9a8abc73f0fc612ec24b800900fd40960f39024a2ab0ba476b47218e420992119c6d10daa08ca8a9c2b706a245461fb83eaa29f06540b8514d84323e8617b826481fb3e843fc405180a203f4049514b844e12a28a4c5350951451e06c81930429451606c80d70d3506b608b81c30359450e83b80c0a283162c0d8513f87ca2f7a208c1f505f2104208dc1eb023605aa89ec06b03e61d4a89dc4650dad06260c481708d7b0bbc13546b98d721c0c35e51398ace143240ec81d0f6544de0b883b0a1470fcc851513580e605c401680e4a2670fcc3845131876e42a2897c6351db21c32896c3d3223d44ae277850aa253170c2f05127869e051c1ba51258cce16fc31a4483880a198c05f82de88e311c42418038a24710242114fcb814a028c7e551218dde447e38c87009ff33fe4040511d81ba036c05280a30d961bbc889511b814a02842cc51198dde1c0288bc9190b4a251288ac6590e11444e326864f0ca21a6267dcd0919f6070463d4817902e1ee2888c24f05b1443e1fe809f01460ccc6bf510d868604e41af510b813e02840ef4ccb857e0aec6654cb999720af46ed4cf9814633e488581c10386341a885ccf9013e028c63b81bf19513ac63768eb0a1fb02940509002a1f722542cf89229aff197416f4cf9813e028c0508c991afe071467c502d807a360e28c902c995b027c0508cad1b05342e370910a995b43ec68581c319593abe757885a9b0743f46c15107a20e0e12885c38522131be4883c22d109944162a78508a207027c05081dca20300b40bb50ff9052216a84fc3fd213d43f667e81c5193943ee0df81c118f908c67708166845f08bc11886d6a1f31c141ab90f78dae08c41f750f581360b9c3a9471f80da086438f50f38a3a113c2fa849ca1e3046c3f050ef813a146c40850ed85ea07d478750eb81da03dc5c550e98dc61c3a873c10b01c9439629a84ac9caf1f3c3e887b5108e395a871c0550125438632d86b6a1bf188430e8b089607185c30d8613160543762dd85dca1b71b443054f2b9e56396a80cd019092d3dbe08680ff19090e2628984bb1ede126a1c0c3810d860e2286cc2bb0545435e31982a4a1ab10b4869c0d70835434617f841a9fb707ac7ed4f01808e3c023adc75b0e913d267a4853ea19f3dec3a450cd8cbe178233ec6330cf9432e051830501c9432632a8648a18f045408d8c6ea18b1c8c39d47e180d61f827adcf5b0545430e15e90c1843e0a8a85fc063007142f610d82bf054542ee08281a30125) (ReplayFast.packedGroup 6 0x1d460780190962038406a8503172a011427b8c410a32113c2a780af0ebe40343ad8c3b03d62f541ed91b0815f025c03a8071181e037c03380290fd61d1c39191dd09be0864610862f17fe0adc15c82cb015e03b4617475b86fa01c41b58073177e006408a80e102d215b42db8c4484bb011404b811503ca04ec07587490e8a1d84392881104ba059a1bec4bd003108062b6886e831f07cc2b68168803301dc00c8201236e00641b5807300ee08046b5817d031e00fc25880e101aa131471985010a9e140c66880e900fa1cec3a380ad037a471473c420189620dac00c818f0a7a08041be817d0eb610b47fb475b86fa01dc03a84c51c02387c71f82e901e647221bec07700e60df23acc315084914f607080d5034a45e4827854e88a70a342f14201886e3fda0ebc1d70e11063e00c836b00ee08046db818f1b5e1d6403b803f196203a42298f3b00ee32c40748133235214f2229c077196203a40398d4100ea367c09991a9007e46b42298dbf03e24702229c07707ca36a422982bf051a3662229c07500ee367c10f82ef01d23d74151418f86d601dc03982011a82045403a8d9f026600648d4818f05d21ce43c9875d201a36fc229875b196246b41f290c31b511d6e00c82010eb301dc26284c31b8e140c6e0445380ee01cc6a08115026646a403a8f171b3d0df62628d788403114c1be820100320dac03980771af204540c080f10eb10df6100801906d6060407880d500ee01d4039801b037a07140df84531c0235e466f8d9303ca030415c837d05a60b346f68e131e7e08641778f5a86fb01cc03b8d7900ea380470f837d031e3b8c39c8e3f0f260f948608e1288a7131400c437d80ee0ba417a82ef1c3a0f9470542d5837e3f6a100c20103ca00641b5807300ee0604078803f098635d403e85030e7632543a3813a840300641b584b101c203548bc854f04020b541be84528a7b00fc7bd4453830203c401f807700ce1c247ef86ab098601f439c873b0e8e04ec6668ce119b60ba427b8d8f19b90df607080d50962153c8bc850309f60604078803f00ee019c38486ab0a7a0bdc2618e41239a01f216ac01900ee0dac03a82d5197e140c2618dfc85ab01cc03b80751ab604540c080f1007e1d6a100c0190986080400c836b030203c401f807700ea0b5465f90cf02750b56100801906d60604078803f00ee01f439c873b0eda1d1c09d837d19b613dc16a437d80ee0f7c7c78ca085ab0604078803f00ee01cc033807d0e721cec3ae8eeb0e8e04ec64a8cdd198e0454418883705de4774784837d21de1554229880284031c1407080d50962153c8bc801b04020b548a142018e0a035400d8201065e450a29ec4c31c89080603a91d0803301c403b8073178a0dac61f8ba9107e2fc40f2811502f605a43b0877f0eca1ebc744875f0962006463080f9040206f40e28b9b01f201c403b8073178a079408a817b02d21d943d78e8900ea305406a80670036030415c9171184a3b74166853d1866218c17480d0a2e301c403b8073178a079408a817b02d21d7c7898075182a0bbc860401980e201dc5f880e101aa45e42a7869d003245c4022804d1736140c62a51718e8e01c403b8073178a045403a8c1500ce04ec5cd850318aa13ec76e8c5f184a11348ee4edd81aa006c06082b900ea01dc0388c15059a30cc17480f7063104ee0e2917080333b743a3807100ee01cc5e28bf102f6045403a8c150266037c033801b005206f4850917b1736140c27d8c5518be0134226813b23ba027400c835b184a086415b8c051fc609628eec09b043e1c8a8bdc04522e303ac056483f80ee01c40398bc5022a12c40d28ff722f610e441f917118c120fe7fb807100ee01cc5e2842d189607c403a8c15086e30cc174837f23ba03ec8f78f1d107e025c5ed81d1173547be0d2853d126a196c82751e58b86196c2f151dd834a0354107477d838a1df28eac045239f03ac3ad5173890a34b62f08bad8da215a25d4c36b00e201dc61f8ba902662eb4493862123b92eb6070807700e212142b485590b6224548f28c62975301c403b8073178a12c406a857f175245cc5f84ba982f621c243ac4f70ad10dae25880e101aa01dc0388d2d175221d48f7854f22f2473c5d68baf00e201dc03a8c1506d61aac63285ef00ee01d48f94bad896245e407080d50a9e01dc03a807300e2147c25a8bad18262f0c8ea81f30ada17c45f791f118621abc8f9c609125947c62f882e901ee40bc24e8011002e45528e7c875175201dc03891cea3df2ea443a91ed80ee01c46938c55097e31828e7d1b9187d349e25c91ce90fb12d45e14875898621d21b5c027003606841b5487986fe20ba43ac4bd175201dc43a84c51c8521d603b8ba9097a38a469381a100e635d425880e101aa153c8bc887502fe413c6e048758342009c00d887510fe1bfc1e7907702b521d630d86230c4221e443e887523cf1964894480f8b5a203c3b351bb86f23bc25d4c56717512ec625e8ba2975347b469691e7237612c425e80710a3e038406a807500e6019c0138bb317462ea428084f70a06153c5d8844f0be220ec3ef87eb09ba16042c58ba523d206ec0f081a5209d47b625c91e780ee01c48f385671a5613145d751eb8432098a8f4c02707f206ea8f3cd2d0b4613dc2b18595120224548f2c5a51281478e0bf8d0ea377))) (q (q (ReplayFast.packedGroup 6 0x13d2771c46508ae178265fc823080e32fa76ec47b22513a9e1d58ea1824e06ea73cc10d0a9d39163978eb49c8314c434b4e3f8b86387a61ac32b1869387e37786049c3b208419e8362961319a43378b089c2719a43378b569c0346fc4224dfd8b4a45aa6f6c5a5163936a62a5850c8e9703ec3a54d9380be0b8a6bcc2230bcd35d619582e28e571cac5874d2780c6143266ec47d0a19336e8bf8e5a99a318e43348ccb904632fe42e870e84af122412b85e69973151c23d84d8992b19ac8744c4f8c362d2a45bc019116d312612785e8986f093c2f14c35849e0b8a617c3070d7130a618386b69843132c3044c19865a0b8a609c2a901c9303e1838696828709440a14c0383da3ba25ffc1ed1e45202608f880897db03d48ab4be9999632e25f3c06d21d90e2607a838897cb07cc8134bdd8a4240425e4c2f51e5922b636988ac827b195c09e4bb9808e3c6a5cfc1ef22812e7630990de97330bfc8734b958aa641ca5c7c65b1e310a8e17882a2909f03e4427484981ee2122420c519108120f6179883c907701bc41d4b8b8806426a09dc04502750f261fd83c89713102475e48c586962312581c65320b9052e0a59130920f2c0c04b809b114a24a448389329617016c12c4b0588ae15a2581c8a5047624a24c9c2930d71263e2fa872092bf14cc6b9494784760b1a487c1b70c19241e163879d207123361a883a891971b9438648c587ea0fa2456c3eb07e20fdc753487fa06e1be243ed02b04cd20fe37983ad106f1b4c30548038b8a194c2f147eb81e61c823bec34b07ea0faa3b6c2bb1f091c8681587208d7b087c35e475b863e09623abc61f0c32188c5b547378e562c343338b108e5719ac3348b068e3f264c30b898e85970fbc1658e9a8d27184430f861d16151a465828b03160118362ac85968a7b1b5c7a7848f8b9e00e2235c41b07e60fba21cc2291d41013e02784bf0bb611aa217c52f23450df632a85d109da191a1b5c22104fd080634880e30d2504f615782da822f017406040af8bea3e8200cc07300e204f405780190962045c25e8bb90a7a0df208bc019097a0dac09e807300e208045c381c503ee045c09981e111150806038813d00e60064100837da32a2f22100c07100e6140c43e4117803212d405791bd00e601c409e801906d612f45dc8bc304022f2428184f7170e2f1c02281c50a32113c09d87450eda1f5c26e858123d22edc08b81e3035508068ca813d86fa0dac00c80af027a10e40bd84b100e2349c29e875a827b04f4057801906d6123c10084b102fa10bc2bf44918b2e13d2217c6ff00ea01c4465856d090a241c30f890f0cb6413c1e1870917ca2334462837f17d9080609e8019085e0804465448f86d605ec21cc13d10e110be09e887f027a121430642d58e6e1c3212ec4391fed04f600c836b015e0df416a842f097206940bc811500e2019c242857b04ba1df42478c6717ea0274227813d018e03dc61b828d180e17c402582190e5504f60f2844f0a32027408a8071092230dc1468c070be2012c10c871f1dae1d5c17a82ef027a313c41f8c28892307942278519013a0384038806705d22ea4248856d0fd6200c635448f82f20694242857b04ba1df408a80e100e2019c2818b9d1716027428c844f091e07945c980f705d22ea4248856d0fd62e84401c6b109b91df603a80711832140c5c7425d822a01d4038804504ba473c5f2425d814e12c407080d500e2019c12e8bf517e6153c28c844f100620dc5f490eb0efa07cc8cb483780ee01d4357860912bd200e17482f717d21abc5fc477d80ce097402280a7012e04540388ef509220dfc3a391dd17da02b45f383e5171109760228097022a0794075825d02751ac62c085b0891f01c403a8503171e01dc41b86af0be247ca217c2d509ee0df405781a502f20dac08a801900ea01c403384fd0d6210bc3be8c1917ea07940e280eb22f609763a487470ec212440b480cf091e09723bec36b008a0df405781a502f203bc8c981e50ef910be1be801900e210ba358c071012e10be25c8b9e85ab0df405781a502f20dac08a801900ea01c403386b1115a251c16a880303ca13ec25a8c1318622e6417480f7038a45ec3a3849085ab00641be88ad128e1ac405781a502f20dac08a807500e2019c16a842f0a3212d46098bef1862312417481e501ee4672217c07117290b5600c837d115a251c35880af034a05e41b5811500ea01c4033842f17e6305c62b8c3503ca112c02680f705d212443b791dd184e0f9416a8bdc885f10bc5ff87050e0e035400d83f722852ffe383850a9753079407b87e0885f0064057837d115a251c35881a50a3212c48bc80df00ea01c425a8c1317de30c438485f103ca03dc174842f1fae3bc24a3c947013a01c427d8b95896a315a4a3c09700e212d45cc44918ebe124479948ef8eca111481248ad86fa47b2437c2a30f3643d241fc071037e44fa248c49102d11ac61be80af003247b441b86af00ea01dc30486b107aa0cbc14683cd0bd201c425a8947115a300a41bc4b101c203542a7480380e21d6e25a8bee815f0dac09980af22ee05e40388019096201cc3ad8bbf0976200c477475b80e202bc1b5817d096205e409991770eb6200e07080d522f2470c2a740af80e20df4057875ba312310a057c07106fa00648dc836b00e201cc1be8bbf022a) (ReplayFast.packedGroup 6 0x183c59a8b53163648745a550798ad248f40998b530c7641e2914d2290a4a48ec27a86c10d8a118c918c6f90ad221140999164a4530fe432d84db0a1a02ec91886db248e1b541f483ef080e06a490f86f9108a210c4028e610e2248a48c98b37172a2c72923c3f90ad204cc0e986f907de21141a09164a463196c01580a516a648f436892311cb148ee26d85250a8e485427a890716a6118c91785eb217248ea91cd0c113d521fe91c881710fd491620383ec90ff06f474b859f167e1b6c922887f08f21884577487f89b6491c150887f2061491e197865b20560fdc01580a521860b6c35c82430a62396427a86210ad200d46c98aeea48b196c3108aef248711e42a384d90e5a143291cc8172471490636983e8a473136c2cf8b3f166a1b6c24291e724262cda917cb4b0c362bd2914cb352287169458d50c18cb6450c24292151dc61c1428684f501c603646bc80c1003e3f5240bd19b102d387619e881506c243042ee4817a45e29ac9178817090a15642b4813323ce136c91c8e1d245148e632c9238a45f205c91784850ab248f62b4813323ce48f442286f921631b6c858523d8cb21ed41b19239846a17a2917c559090a479c48785971f0a48ba919c5c92463091c2f150cf8cb20fdc60990cea45f299430d8a4ea1631b745ad4817a45e205c48789f2902f42c49178559121e165c5358b511f0a28dc569823b09d616ec2ac84db2462208431a91310cca2d9c3378b590476156491987cf0afe0294742881722463c6c54e4817847624ec0e3881708d215a40a89235007148c619e8815246148be858922f121e48e42ac85971f0a48f492088450df2188436d89dca48348cc11d8621137d48f648789eaa47348e49208acaa47315644878597216248bc7c2923d24714906858922f0ab2243c2cb8f85247b48f411d9233108a1be436d923f8c422bfa919c559246548f63108a1ca47315644878597216248bc7c29238a47719c454a5239920e48e436086c50b7e1be45a58845109a1ed43ea8b5306be071c09c84232246268c2038a95078245c291ccaf509b6186c5a58b530db619c437c8a95108a09dc40f86350cca48de7428608a46b09c43044817902e4372919c8130f6a48c686e90c106c548be5318559121e165c7c28621149d48b613b91ee9f0b196c23c8f850a8e15a402c850ca18311a40998568a16315642cb9131121e139c275865d07ee1564052922d18260c8c86090c306ae42c41f4522d80363e1486f522b86a210641f4522996ce45fc5ac52278a621ae2338c4090686396c7958d0b108a210c42681e50f6a207c3df87d5232e18d474e84210ce203dc87852258ab2488e031922180be15a282dc1a920b5487e337917f1db243a28cac659232948762d29204a4370d4437886d6a4330cf48cb4d799af20ada90bc6cf0c15485632c85251dc613d28c9c6591d2e170c8c985e10a6211d427a521390fe45fa908c41b07d1483e31a8ed9234d48361a883f0a41710247da44e5814a038c272803908360d641f451c3861e470a902d17f1db248128a1c6592285482610381e0a40f1b3c3024d798b9235e283ed07d06b9481633786e30e19480e1a1883920a145c613b9170a403101c414834107d147fe1978482a2873b8c8a184f4a3fb0adc1f451fb86a206ec1f74fd583763f541f6481d903a0d72840c8190fc90efe1a890a308261bc41df843907511e762dd823b0c6a42043ce51f986861bac39451f786761afa31dc7b5103e18ec1af51f5867210fa8f9c6652351205e40b83629e633cc435f51f1a2d23c8a79ccf390d7d114e2298700a3df0d448f6c6f3075945062e186f3228147a654e919d146d477611d8ecb9d96396a8e8c33b01c91e762dd90dd08d2143435a86bf014e199418786350f3a0b228e7c1010d71473638b87c4a39310e446651c383ee10928dfc30707d146e620383e89ee30cec7b851b783f626028d8c5470d691f1637887c4a3530c3c35c519d8476465e1a1835ca277118c89d51958e2e1ad28c9d1d30c120a0435c518987e6425a8bfc5bf0cde18d28bdc701050e1ada8bcc6650c0945de1f9835108260faa8b8c6f31199455e38b91438a4a14c435a50b1a1621ae28a0c2770c1543b619790ec9c8b1024722513f88ca1752898c5610372165a85cc351217142c60528531061a42c27a9cf5310c143b612782daa1d70b4c2f44fd583763f5286fc01911e5430e1fb90c2a19f0c8c860824905b5430e27d8fdf05bd3b2e1a18ecaa1830c8c01c80bd05bd42c619190b101c9426e231812f044e13d2839c5250a9d41760fd89a29aeb0ff46ba504fa0fe151c2bf4e019c021be231dc6c50c75409e05284570ace00e40d981de859f0ab4052802b209e3964242856907ee41fc167857f0282409a167c5470a1a0b3c2f4504f8046121c05e903789ea14942864b05814a00e40ad8b04a057008c24380bd09ea15142865027807211942f05011890e4132806c3bb074d3f5e1fe90969f4315a42bd8f8f8242056a7c2c4791ef604842b44f2b88123caa47dc01911f53dee23c85691b2715e40ad4c1383720ab41fb8559182600e405b84870a1a15a40878d929ebb2c545bd861516e53cee07184f49e331524072402b80563c62797cf2f0df13cb619782e29e471b9c204870e9e3709dc3044f1981c213d278bd19f0a4a3c262f08ee988ca)) (q (ReplayFast.packedGroup 6 0x156427b856907ba243c2cb8f8511f60294273854b01ca13ac32d91310afe05440cf81a1031a00e41ab82b1218609e437a900f04560c9c14a427984f210641d3458d96be299c5a6887f14650f761ee858d0f3b00ac38b865b20ee455c27a8037006a008c231857b16090f762ac85970b1a1c5c32d870907ba15dc2739131121e02943ce8b490dde3a1440b8825090e22dc29e48258cb63e842b4801b00b236a407243c5876223341e281708f3b163448785590b2e201c38b865b0e120f74820919b0aee44c405284db104a13dc243882716921bbc82a853d0cca1e7400c8a1c9693163448785590b2e209427b87170cb61c242738f3920a92a4e09c81fb1c89209e2ac80a5124e209c377853c904f420c57a8b1b1696124c56589eb0af6159c10889a3027207ec6874825900e1c5c32d870907ba15642bb84e7014a3e842b480210036489402c80530a1a3a142a580e5102e44fc36b86fd064e0a7a40bc7170d16182417e86b6900f196c2ac84850bd248947d0463b851218222c6c63b14d6196c40b802b014a47fc2c6902b100e480472c4807a3fe163405f865b102e40ac01587a5241e467a3d2c4f70a8e183e2b4814d0afd16368ff83f92336196c31d881700563a5c05284db0f4a154436686d10daa156c27a80e30a8a14c491e8e591e76464c20d8ead07d206a415084392062183c4138825100e2a4c2c68fd516cd2a4e5498ac908122d228c9c55b09ea14c42ae86d50d9a3a5c26d92292326101c413519387f20fa421c83b1119a065c0b84f3b902e156c27a85450daa205c31d865b09b62d4424291931e7646e441347a5a3361e9490e8b510b762cf45698a3716ce2a74204823b06861b9c70e919710b61ecc38885830e51487690a8ee306ae48723d2c3f90cb60d44924922f243a492c5a883f909b61e942348827080e0fa415090311042205486e823b146d209e5b3921f16b11e961fc84db0ad2143405381d307de0a8481888270f4a251c51b524b8de6173c36b521d87f2196c2428f3b0ad214340e983eea3ff18ec40b8cbea1f3016486dc10101813f562d28b22997f2cf42cf89f2859f196c167463ba336205c65f8033006e13d4071863b07ee0ab48ff8fd48c77205c65f863b21f2436a903c43907d143e61fc803709ea14c42a280e306ae00848cd865b00563a5c052920714c643e43098a65243a10e430450f9a0ee0fe401b84f50a62038c1ab8e970a1a43e436686d10c2629943079229248710e490852298da21b3491450f987f200dc27a80e3014a15a40e986131d5a43e420d86f314c9481e32d9232a40b17242f04cbf902e196c01580a5197e0fdc8158e5921b602fc81392050a1947ee1a891fb02420fba65fc63b102e436c771865b07f200ac0528a6314da48bc92183f9245e1b6c2dd802b2022184c5328cbf09fa409a65fd01107f2196c0158e97014a136c2868569028a074c01c8465240e19943458635197e3ab2903d207246949261fc865b005602941a8922f246a06cc91c92439cb248f605d923b890e143291cc0a5202200e422b850d03a615a291ac3ef07d60c1415b522f8cb6149427b84f508c648162b4814d209d3b8e1fc919b0cb600ac24292151dc63cec902850d09ea0d4405d84e4a40b0fe432d8485242a3b8c79d850d09ea0fbc05d81b3044d436e31d88171e2f271c2cf8a5a8c77466c31d4d9386863b3243fc6db0476380231dcf17102e21fc6c9863b017e196c815802b21b64814907d02724030ab48ff50db8db6480231dce9709b618ec2dd8ad51586184c566917908f2436a8bcc6211571436e2a384d91582169490786650c120a2435c463b8c2600ac74b863b090e115c27e8479204e13d43108531246a2bda31dc5d7120e136c8bc861307f2196c0158e97014a436c31d86cd0da21b542ad84f501c61514298850d01763964917860f087209ec908522f94622c7411d85a50c421ae457b84d913260a3c6f3463b8bae241c26d86130db616ec31d8569054204cc92386711c02143411d85251462283485c84f4a1b716ec36d8613166e28a411d8e010ce204cc54685690de609dc86d51799d2e136c51c823b240245e4310847915fd480636f8b24a2f316ec3098b5b0df238044228133103e15a431a86cd0da245e26c9cd932401484e36a855d03763a3a6c9c9f50db6364c23c862113ad364e32d902b0056029426d8d9305420ab472c863a9b270cbc32d902b07ee00ac05290c305b61ae412185311cb213d43108569006a364c4eb52019d2e196c310924313ad3c5e43f88171e2d41e60998e009e2f41e49008f17017e196c81583f700563a5c0528b530db6481422b8479204e13d415680e30a6248ba902c65b09b6467c29290c309ea0a84231863a9e2f196c2428f16a403136c4f589f5242a464c36d921313d941e691c83f920f2196c26d8acb15aa2b0c242921523263cec36d8acd0b7e45fc902921f1042160c900463b8ad204cc37c863b10893cee7718f3b1af141e61fc802b1d2e029483c8485090e115c27e847916a613d40718531204e48bc21c80d90db60fe42b386f903c2077c42681f7228e08541f287d5224606941d38a94a45f0d5c917921d8b9e48741f486cd083648a613d860ea04f0fe4813521d80660d5c29e83e90de6106a83cc65b1d2e136c91482a1087241e436686d10ab613d407185311af2) (q (ReplayFast.packedGroup 6 0x49cc58e4451a1261b041df83f9210e1c4c2dd873108a21b942a985a50b421dcc386885b24f62a6c3089273152d1dce9398e128b4316ec84986c1077e0fe43898731210e11442d285b3148a29a4334857b24ee26040b19273040235f2228c5bb037a296c5148b17151a2cec11d86e5068619a42d0927f0fde208442d8635249a0d742d487b309ba11443944731967e3e7c51c471387f249e4360d09d21260fe4843873106a20f1420388b70ee629f4465885d0d8228d430f857714391b0611d86c116421b942a985a50e22216442d88610f6a20043ea857b1352108c1b1817b0ae11b0611d83150cd21a9c389870f0b0a1b0c40e86c090bb282c534885d15130c548b448cb87f2421c4658b6494fb0fe4019913e919715ec0b8861116b60f0c91648b795a2187c2bb8ab890bb29b452c88b714d11dce52d8a2916762cfc944823b062a19a43534731a10e16ec53e8731141628e45148a25146a283433485531e4649ec42d47318b764a1418a877321fe19a46fe823b0d4e3c8c4658a888d4f16ec42c885d10261e7c40f873121ba0b2431a92650d4d37f65228dfd14b143fe2dd8f9f953e2c947cf8a6c8ee7296c54692870ee529f656a8ac31582292c5688a7d0dca154c2d290fea5132c5c59d88b7167d4a1e5468409167d4a1654d8b3b14d22c847cfc23b0686154c3768f9f232d4a0e37683431f3d4a0605d81e0a4a32914536924d14d1384e709925116c949fe1a1927b24fb154470e52198476486293dc3430dda20a293cc34b079649c287fc34321fd49de8568173006649d61ac9234a1ff43fc926527387a64482938c15706e1177623485dca4cb029c23484db24c949be5c48eb9232d48a611d92289997332c936c5bb0c6d43de87b9234a4d7139c2db526987a61102933cb05107142761fc834b02ae4272932c53b0a0d498e3da8768a4c314bc2d84f198a863c6216ec07705b9497e0db9002a4bb3ff42574e659cca1be292dc407054223125c5c3cd17154966410885b1e71455e1fc834b241e00e48ab80df0836231292bc05d03bd49563348f22a1130fbc84483eaa4a70c4c18880d0a4a3199c5ad524f85f60fa2926c6690dce1c32924c2710c15491e2e185e4a48b19642f4523980ae0a6285bc5c3216d48be12a85e8a4533e2c1ae521d8a52139c2825105813e029406980dd2209485627a8508a427028401291c8a3ff43a41f45157a3fe455a907c0a1005e48d2555c6db0dc21b74555520982e20e9a696c4851a5948162df86670c6d34b68498d2ca11b243c0db908ca403182c30282750d2d47fe06f82b6a3f70fe486751e78c46294a696c3f90cbe34b42f085e90da6171c74d81d3206d47261f583ed014643a28dcc0a101460fb28c9c0d3042a440a8abc3f921d200e489fc1b3246943ae06c85b0a1d30d5c1ac8038a19f076c0ef80ff042940de81b850aa18728cc56790c1862a1082853c2fb056d41f612a85e4a0571b7c3708a88a04f119c01c500f8db63b327c2c669234d3cee14187009e7316fc33790a721d13c260a692089dc71bcc13b85c30c0d2c162a886c716093b768b4870e9d8b104c1a883b1119a0ef40b848cb8b4a232a696c65f1a593ab613d8e458c16181c6d4c535094d35e632f8edc98273c8c204916896930a849224b059d8a15a24f7c65f11f712142f443c58de20d441fc83e907d610e40d983c4916f19a4372870e858b0fe43d087d10842109420381f707d2078415080a7058921fe32f8807890a44a2360c6690c6a1b0438747a58e5a136229ec03906ae14f23ced0a308264722015c02b0f4a06343ce47a5831a00ac2c6c58d16b900ae0159131014a13ac242865f1262139401c92250bd11396242865f240900ae0c684e500561e765a68b5d16be15dc30f8af8859f0f4c6b7402b890a2ce4167865f07f21e7401585e08f3b1b442f0477384763ed2015c4850ad2197c01586d30b92119491a84f50242149491c81ba89cb06345ae84e50b1b18745a644e58cbe1214784865f16c21b6c24280e301b214946bc850d04921b442b4924704f301640604249890a43320c6c3dd14ce063412483dd09c9092612480bf0cb6063481583f70f3a00ac2c687a5233e09e4813458d817e196c81583f70056029472c8279855a090c170424984920f740c6827909cb2ce4167c59f13dd09e65b0879d16be1b6c167879d14662d3411d82790df204cc422856910261ed4234907c859f1e7432d802b014a156c27a8545247a396410b8b5f0db60fe40de84db16722c7c2c682cf0df204cc053884503be20140d48b94859f1b6c59c8a33163e2d3437c85a504762114421879f0f6a201473082c706ba2e5438883470ee5092632d818d242a1214286919b0056201c1fb902b233e43ac43f82cf0ad20b6c8fd824909ca3c2243fc02b014a484c1568e58900f121432d919b21824814771418d87ba299c0c685590b2e243c1ee88072336196c38b90410e2e2b3c5b08b4d146608ec8e68a990812465c7da87b3061e398479186650d6d209e32e9040831b06341ee8559121e165c27384eb2262029441385591f0a2d7c5a6862115f1209e2ac8f8511f6196c24290cf23ce15a428680590182035c08088258d361ae213ccb5f1c02299a0c6c5590b2e0f744878f8511f609e427b8569026606348f3858d16c109e627384eb0cb6029460990c2831b) (ReplayFast.packedGroup 6 0x15b44a84f3989d61412767cff522921ae2764d1971e7a41aa762c1b70ab216dc2cb4ea3828a0fe40d9813103b6064c8fd4e658db6441c7604e1d8de62e2c36b4df1875a34b609586d697ff12e48d74b95869a0d3c01c4b8b86a60d5401c4b5f9be215b46a94b498db6399216ac6db05a92cc603691de95f3154c2d28ec8953302fc2844a7d933229de2d2899494eb1bd436b4a3d8f86216a519c6f11261048e09181250dad289606c821492630d541d44205840a0392483c21f17fd21762b085969027195c1578405017e201612782e0882b1054072454d8a9a42523c7c4f90e111c362a888388d931b6c36f8b308d8b1b6c3708ab28d8328f411d8a748ce3115425546318b7618d22d3c29d21c60a5a2d0c61516f11636372909c86f716941bd4571878e414a2a6d0a524d90dbe58f836e87bb102421043bf81e202021bdc5531d450d8651f823b14ed0b3e11d86e7233a49bc1a187bd0b061b22026c4091ea63c8a015c02b1a5a249c49582cf16a20d8436a834106960d44531804d15290d86696802b059e2d445a986db21262cd41fc8b1b0df2169436d8845108639841b0905b0e210d867308b4d103e3ce45a587ff100a1b6c2a985a5172a15c438891a70c62101c41c83e906f610e45c58a94809b404437090e908e648c2015c2cf00560d2c1a8804d14ce2d7c51991dd153101361ee836100560d44696804d077e153430e919b14690efe2dd8907077e28345148a39142a1c542048587243e19c21dfd1dd077d0f761b085bb00560d441a58341148a29b437083dd14b6163437c8845108620e47308583233649422c6ca450dc2292c37c8409108a210c41c8e610b063b3a1eec02b06960d841a88a450dc229b436a83f9036e415c2cd85a309b616321b0c2cf00560d2c53586d5146e0d042dd823b1c3a216c1a88a9d127624fc1ac835716ce1b9c0268b3d202200e4239856902660d843d983dd0e522b4c2c18b888b1b1be44228843103e39848188b491d9d013601586d5211900ae026802b059e2d7c696919b0b19013602685bb0056424c4988a7d0b42428c15084391d8a1b6437985a7144a28a451c8a310b4a19bc42e870c8b4f00ac026893121261684851843914fa3b1437986cd054208ec2dd919b1c2618dc2ee88208b4316ec2a68a2514521e3c506454da3ba18748cd8a9a87bb08ec59e85bb0686168489f8583233649345b1404d92620b3c51b823b21262cf45918553009a2a7437685a0809b0b3c0158a7d214610e476286f323362d643088b62805724c402682cf16be424c1ad8d2d0b66163401586210d4e2be2026c54d126216ec84986c10db601345128a290b4a1e3c50686f907f22114421881f1cc23ce47678a31080e1bcc13b8ef9226d01362a689310d82424c2d9835b07ba3f5430e8621009a2b9c3628b20809b24c4696890700990b162ad8e44809b16942a9823b0db616ec37c8e01108a210c4238133102620e473087ff058a43741a283470b4e3b3c2b7831106260134206806f1f4d3f5630e862115a21b1455c43bf8b6616ec1ad861d0c420efc3628a8087bb16cc1ad861d167618841ee86a715dd1e3e2a987148d831534849893106b616cc30e862116ca1b1457f448f8b9a123a353c65b08f21e3a2a6c2cf21262cf44988b230aa616ec2a685b315a624c41ad82cf146e08ec5b38fd516461b942a986a716c60f741fc91691ff615e41e08afd0d82101c388885910b6204c40090ff21b93fee32d82cf07f215fc8278ffaa26f29f41fc83e9087244da8b4c6cd0de6177492c8b588d4f19a418a86a70e193e7e2e7924897171bcc84e493194fa0fe49078b8b14ce0fe40ab837512623e7a828c55b1af92e2e8b49051171618748cd8a68a2d341448b4909314962e2c36d8a5b07f21be44228843103e398479c8a65230229145c491e98b4a29628c0c2770de6296484ec7ff1cc2154c2d285710e2205748c0505187f2055c1b883c7171645a436d905107f2055c1b88375046a29f440990dd08d215a42ad909ca30b10842a391f2a2d329b453e83f9241e055c1ba89411f3d2e2e1678a6b059e0fe40ab8371078e2b4c8b48b8b135545a61fc815706ea3a6c0db82cf167a2d9c59185531faa0dc442f83b51539217e37281631712217c2b851578776205638d91f48b4316ec2d046c58a8e196c1ee8ffa8bbb205419e836306ba04cc36285dd0ad144fe42c885b24fa20e287fc4b50add430e1a19228a13b091412883b522ad3e7e1228251163e37f672c8d7d88e615a258fc24504a200e2466c6f304ee1734250860a9197106c18683090c1122de1e8905290df196c286485d9db218da40ec71b07891dce173886e8e2b1b84901454d953a4a0c8f444518676153435c43c58cb641da1dfd28514690b3e2288d2d078a15ec1fc9093166a0efc54a89a3163616cc93b816316a6169416743c59a5a114456583f9210e2d3c8498b350ee62a542288d2d169a2d4c3348a2f062a2c6c1e285a50dca101c8b4871487730ee4938477388a234b45658a2f07f2421c5a78315169a2d4c398c4090cd247c2228c73108a20fe48438b5d0c2249cc5aa473188a20fe4519909d14ce2b3c849908716ba2d8459c823b163e1b942d2926f15320f14203871110c21f54861471381a2202c2d646c186a2481c46645a186864612228c6c107f2421c2288b210c22))))) (q (q (q (ReplayFast.packedGroup 6 0x28c1839248a3230714655516789d6119a891c5f12321263e290898e9c0b149c2564dff877609dc14b4d858f8620041c286c70ae532be8b39122993f327c6ff85ed1c09327e2f885ef1c9906fe64f81c3037e32ba64fcc9f038a361294bd297190133de67b8c749f7f1a5c7df8698a52f343c0e08d0099ef33dc0e08d04995732ac0df8c9a9b03070c6c0529592aa22bc11d88c6a5270c3434b52918066056a947c12302b54a36631858b18bd3d062c081ba99cf3d0418b44c7898e3fa25d2cce702fe2e923cac21b05761e52945c17b18f54a26173831aa50b276430f89fca507049c0b84e9580a63a5293fc105042949f6296845d095d46f62f7914d0f22206c3135191a05e12648c1c01122bf005c76b510995aa27d40fd89aca1bf1964836488b8ca6222a842c5230d013fde035806d070d1c963b087250aaa3fea7d6c15306ed3dd6079918301013d46185836a9df7081c1ff88b69d9b144429f4ebd80c60962757c6890c0d37d61fa83749abf1c1c2f14d5d82ae42a26adc655212d0ee61a483b89ab309dc3798d578b96181a61bc3fb186d355627985949aa70f1c6a3c24b1d0d110e1f99249088533a693983d3231632e672a8296877b0ef4103843c87670ecc7634c3787663fba607c06308ad2efe32e91c497771b9c76447eb85d21faa5afc6e71d5e3af251ec2b3055200aa4a0c0a1021a3bea49dc0fb1ec124d60e981ba925b01a47a84927821201c47ba491581460c0c07249018a32113c24b48f3898e402a472c1f31f59233e3218c0e9177195c2e28c3691171714324487181e60202431c5cb207d20fe0be81811a8d09761fc83ea843b1c6c84240e188f215a200dc47f2321006648090df127601d4038801911e624b400d88bb01c2233c0b18871079a0a6c1298927043a187449a421d80ea01c4479892d003622ec00c80e1119e058c43883cd053a0ce44a0821d08122392070c6f3076a457a00dc8f3125a006c46786f30032437c49d86df00ee01d4304913f24f220fc3328863080e21c41dd88e50df209744268ecd0faa05ec211401b91e624b400c80e100ee01d41a186090cca25042db821d06fe006a10ec07511e624b403b86090cca437c10e893a80370064445801b11ca3c8c51e8e9c911701dc03a8df50ada37da431c07500e6019e36986cb0759006e00c83d1077621c40b188ce8033437c49d86df00ee01d437c88431cc223cc49686090cca00644679279080e218a00cc07500ee23cc49686090cca437c5af887112761b7c37c88430ffe398400c806701c2035403980710036222c6b58bbf053a25042db8f2306f62d248d385a911ca245417a87210656243c07480f10182083c65548f3a1be24ec00c88f300ee01c43098617124e32e449a488ba1be2d7c438893b0dbe1be442187ff1cc221143da80e100ee01d43048665128216dc791837b11ca24541e3890f117644344454b5f803215e447948638e1e250241fc07700ea01cc1e0883e84bb437c49d807500e60d041d88407043b2d244a0406780ea01cc6aa806721be24ec36f83c1079a233c88488ba80cf01cc03880751776437c49d86df01c2006c01488710afe12c46aa821d00ce04cc0c08d5f1a7616c412e8ff7237a15641e384370e1215a46a984d108fe0a646ae82590d4a197449a406780e601dc03a8d5b0a3e437c49d88710afe12c40388bbb0dbe218c033821d007e060469d8ff7085a10dc6ab8b5f03ea03cc1758f50843b01d4039887100ee356c0388bbb01aa33a42b38d590896010c10e88bb078e055c4728215111607ec69d421d90e201cc03880751776437c49d886301aa019c88488cf0776239410a8d3b1c023b340fe821d068e43168628080a2130d0c8848386a1bf15dc86f527b8cba1c6c19986b6a4f301dc03a80730de644fc36983b0a07b0fdc81e5277a07e0abc920503f8cae40fa8a9d1c51e8908be183822f22a530d61fe8c3497db05ec5f6508d8ca24232938c0bf202d15c61fd8570a4db196491742578cc6095a932c6611891463e38b8b8ea0c3197c830413d87ee04f25dcc0ed177144ae32a912aa03b0fd48c74189823e0622130c06d04c13bd60358ef4a033079c80e4bed83ca3fea418c4c1008601fa00ac17f17da12ec7448831002a001480c433180aa3afa190c3310642039292cc053012542662009098a4a317849198470a49304347935231880a39aa8f9c1391d99457618090e6a0fb0d541a986f322ba170c466847120fa2e2a796c65923e6101405f824f1e5948a604f80a50a15489e05080a50b35484e38286bea41f05b41d65207864e1a2c35c52038d9a1b3c09851f5864e1a1c35c51f38cb200ac2e28734a3e30fe405080a301b63f4c90951df8b8646be37982771c8920ce2e38832a05b03a481651818cb2122c917517d8da61b2c1d551698bfe1b5a89fc6f30c153a8e8748ea2a26f442c0a691929d4739647518038a20f04940ef50ff81ae085286ec03903664722852cd3d17d645f45d5509d890a1432846c6830c9141ae05080a307dd38b638281e09c47388c716870b1c5d38268a286b8998b2fa47048cc50582374a22bc0a508ad416e38286b6a0af1514913485d8a5216da0dac1b510b9413e03185e0a063049c0b9445788ae00e27fdc11502d13fd608086be9fab05c41d6472f8e5e0d727d3c30d0d353cf6373906a92a3) (ReplayFast.packedGroup 6 0x7401782590152034c04f80a10f8a225494a8bcf171a07041098be2815302a443380db047e13742f8894912c223644b181af0546256c2dd81c30daa1fc4896841a8fe3247c4608799129e229c4759227059e2472151c0a501460a8a0d7c0db01ba028c05081ae89bb036c06e80a3014213740d7c69b035a1b4c0d744dd81b600bc13f80a5182e028c0758c1d0bda256c151c6550c9508fe36781c381b6028c05081af88d60fc20d6c0dd01b60294051911281d730343198c1c8153036c05180a1015203ac36786f308d503ae05480db0146028411f84dd01d6181436981ac81d708fc26e81af11aa03ac054886701ba036c052801d014600bc7e692930cae070c1cd82a31195070e06d80a30385137606e80db202508fe0d788d501d602a443380db0146028411f86d308d6473405280a1124624442b68c690b122f8211fc1af11aa03ac0548867003a00bc305823f0736232c88782a3923e49cc94a8259122215b4604423f8146182c05480db038702840d641af8152036c05280a30142166c36686d10daa182c0d6c27708d503ae5ed80a9014a028c05080eb17a6309c5de8c2b0b1606ba075c0eb015200b40d68177014a0e4c62041af805a05dc06e80db014a02843798393073e182489f8fbf0da216747618922835b06b42c080a90bd6219c01680a103861f9476d81af02ed070e22785190bd600b424e81770726445c62241af86f20e7c35e8bd10b16306a0d6c02d02e243f42bd892281d717ac43380a5013e02845db8b8717962f1c2c5851f03de113c26e87ed0fde3c347778499035a12d45d18567178502a6433806f014a027c04a80a3014208fc4a8910117822f6c69b80eb176e2e1c5de8bcb178e162c28f844f09ba0bc42c587f10fde1fcc3cd8eef0eaa2e7c0d780a900260a8a075c951172e44045e081f10bd601bc052809f012a00b405180a1120a31a45d08be1185614641788bc90fbe3c34789876f1e1e42f47ed80eb181206f40e18bf71f262ed25e4c0a518d2113c28c80a117c2027c5d0806f01a6126425a8c5b0af6159c5da894f008a08547888bf6920b15b44824bc18bd602940508c4d17ae2f6c5e08bc918a12f6e06e85b69793113c28c858b1ed220ea5cbc6ef0062009400e80a10e021c148e449518dde0f0c1d4423f814602849068bc912e217ac43388df0dce029404f8095014602844a788ed08122e5c6268bd71846146411f88c707ae0d0c0bc8bdb046a1cbc7da926f1d9203ac173895097b708fc6008799252908fe0528c4d089e14640518c23013e2e5c46f835b079a44044408bc102c612743ef87e50f063b6c8eb8c1105060a1c6008be9008e086c11f4bc992e22f2437983a89793237c5cd894f11d92e6e2048c3a97230ff481a43a984ee182c36983a88f33028c0508798929f028c05083f307d9247e05180a107ea41d2451c83b113b3db45cf487b97222fec1608c1e90cf21ec4338c3f113a228c91388d581ba16e2451c0db0146028436686d10daa182c45180a101460fc2451c39108d522760508bdb014a4b4a433c0a117b6028c61280a518be037406d86ef10ce1c0438187171f963f342db8c65251a166448f48678dde028c612809f07aa0f3c45182870506227461982d9180a0aec43348a38bd602840518c25003a00bc60a860b23ae1b4c3c48f131146301474782589147028c612809f23b22e6a44ec02d07860f540b98bc50146309404f8287050630cc16c8c05057622740b188a290f7036c069802d005e21ec96c911d11aa0f4c1ea83c302e609fc5e28c150bde31944a78bc9042a2fc25e4c17b0ace2eba4a7c0a3184a087c0168173178a02845ed8bc91e8a312a46ac09f014a00740178c5511aa176c60283cf202e096246ad2dd129e00b447b857d078621dc0b9890b25b623524a7c6150c32253a96ec65b24514b6e0b18bc4a5b3255430a861111fa25b496bc0a5013e151c96ac65b0a114b4e2cc928d124544760508bdb014630940528c5f01ba036c88e87010e061c5c7e685b70b323194325928d123f18cc48f511d81ba036c017911d0de21a6c13f890d98ca17bc60a487b92c2252401692d311f2187c4ae91cd11b230fc1ea887b02e62f140b1890ca5a700b42be887b02e224345e2816311b20f0c61f52d18e0a1c1c19786bea59f197483f4bad890a2eb483052cd8e3a16dc3788eb6a47702dc1fb866305c20b8c156810f247600e2965c2ff01c927464e8859f15854b261fb92c7055a47fa963c03903724722962c0a3014a3f02762c485233e49c42928ec51dd24aa2762c485233e49c42928ec4868f100412582da826f0d1c09b835e9b0b1b940b18409084236143e852c389d21412960c30d0c913e762988f9ca57f041487142678432099a95ec2a907d14aee15790a2a5730864174826482771cec3a3813aa56f088c60752b582e600cc13f52b382020782958c68b0d6d29f653e89aca55f1bcc1d852ad862a3762955c2ad1d1d4aa612786610bc54a9e082820ea2bb14dc8ae52a5852e0a6404883d6a54714dc297901ea54301a49504345868a0d7a950c06b00de2f12944c0f30d4a4a2294fc037005e00a401083f923fd339e6738f3e8c6f19a431b519180be3a640ad81b907d5423629b92929b03172c8464caba3223604655529d8cbe17a2092c121024a165a7f7c3b51fdd4a6e341901ea533)) (q (ReplayFast.packedGroup 6 0x21fc47c42a38cbe0a8a441c661186921b61ff8fce835b443c05184dd00561b4c6c081ac900b0074017880490d7100c0ab910a90d30094310861311f121962cf8890907f32bc5c44025804a24fa402c32f04b11a563829192804b037401880250aee129a26ec3f320d5114e19786b6870b02849064025923e0092054c6cf0da61812012c025015224fa1afc09f014635fa0e1cfcd0c9503ae0be8d1a81530d7c05480eb03860f5426e838501b6034c106841b003a00b40ad81730142114c34a880502fa06046994805910610244344695814234d4656817d10c9114e052809f012a02842298c6f1a0633f46808cf501d200f417881e7097a146449644dd805a03ac0e183d502e602a41af8079070a21ac45980d3005a0074050815b041a222409c8ba519e9070e1af81c2815315ec05441c381b6028c05081c308360fc41f686cf0e0a1c02054c0a9070b0e141fc9102870b0d7c069821481530d7c069820d01510d7e06d80a30142462c896894f0d9e11aa054c01d005a056c06e80db01a60d7c89a90fd013e02842bb8bdb070a2194054886c870b02940be8181107e350c6a0858b09b90d7e00e802d02b6029404f80a106be232c65984bd070a15dc43643858d2a12f41c2857711c50e1606d809f005e07ec6388d0901d200f41e18d830bd617c413f8d0486bf0074016815b10ca221434a888906be03ae07587c486bf21940168173110e114c1a1835f0f661efc1c28409112d0e1603c80a5070a2014078817f070233c46778bb105de14643904805814a027c6878c71205a34421c2c6eb07060e142f891e28d2b00b48c583d302e634f226ec4bd11e1114e0518cf91a0e33ac0bf886483871bc438080eb8e0a070a054c4bd1195009601280a901d61f148e68703220a0a8e23d922883870d4483540eb815203ac0e188af08a623b434a82a312c202a4962896701d6009406e80a3014248341a88fa707de25c4383866f09ba06bc18a896c8d2b114c47680a901d6070c45782a312c24b144b380dd01b6027c05188050d2a25b433383151c1a333c61c82bf050a3782402c0a901d64b1415180250cb2137606e80a3014248341a88fa720b60fba229c025014245da075c025014245dc26e80a9004a114c1518961258a259c06e80a501460284140828f241a3e9c4b88c9f0cde03ac2f88c6489bb02a401282a309ba196447d44dd88a6258406d80d3067e25b4330824f0c3217a423d88fc88a7036c069809f01461f148e687030e0a201419f42a3804a4504054402581524b1406e80db004a0a8c229828f0512479426e44538b864aa444a80db01a60cfc22991e5050222da44ac5c3258a037406d80a30142253c23586cf0672480226ec6970c11114e06d80d3067e4794146889511be23b45cd8970854702a406980db118e009426e833f0cb2028c05088a705460fc438b86cf0da6114a453c0db083613760548025114e028c050894f085213741f748c78152028c05088c6914f028c05088a7118f4aa43698e8e914f0a3c06d80d3114e0cfc32c85e30da6036c05180a108360fc2453c0a30142253c21483ef0da64182012c0a9258a037406d80a30142009420388c711aa11ac7d386d506821b3c86f912d12da237c4b3897112c2325437585bf243e216441c8587114d235606d841a919746b494b44dd89ba1b3c8968960918f009405492c501ba036c05180a10b86106c23586cf2402230632c91c4916f036c05180a1106e11aa43dc87b116e2e3415d8b92916f0af415f8bfc804b0094151c0a301420fc41f686d5054500960548025129e22dc44a84dd11d522de0548025258a037406d88950d36137445b87170cb21ada26ec0db01524b1406e869b005e09fc26e890c916f036c06e869b12ba258c46c895b0cd210246294895a58a037406d8e3f0d2e196438b888089bb17c426e48818b861bbc3058f3b23a51fc632f91d2804b009405180a107e20fb436786d30e0e1c1438082910bc5009606d80250062007401780a10fe209fc14291d310cf1c1c8e447f1a58a237c3f8886712c11fc605180a10fe20fc41f686d31abd1fc696289670b7e028c050823504a6231c8cb87b323f215441f682a387f2489c87d41c3813e028c88841af9be617c471040a981b6034c00e802f015206bc0e189550fe2024c45b896104fe184446082a3129e247c3cc88ca854725b404f801d014600bc48f82a304b219741fb82de8547247c46384b1110200b400e8297254a10b41f99103112a056c09c82a29183070c4aa88b712c218444b680db005e09fc147832f0526247c94a8de50be2373245bc1c30146028446a88b7051220dc1f848b783861fc446a88c112da1e64457801d005e247c4a783d704b222da46ac0db013e028c050846b106e247c1458289050a0b6445792951ba2376415e8cb69197096495248b7a52a4ab447647f1838625543f88961012223f430f896d1182036c20d83f3034622da460c0a31b02237c04f894f11da25c4204886705120a1416c8cc5115d229e9138922906f1b3c41b48678c12028c05083f1115a485a3f8c615012223f20e1c57b003a034c0e142a3813e028467c8cf7252e17c48eb862b10361e4211fcc730bb631fa0e1c577012506be054893f239a1f1438180a5013e142426b9104815302a406d80a30142483448f90a306a23f4c8358e8f0e0a) (ReplayFast.packedGroup 6 0x39c06c80d701a60e245c28109020a2f8c6428c7118f2144c35282e705762f243d34389843608d43008c810bd6039c02084bd0102360c39c873b0e82320c1c487830f5e31e417382bb04820c6411f86a509ee32121c4c10f190a0e242898517190218046444389821631c40878c8501ce036402085eb01360e84640838910a20bc41798c7d191217e42ff8c27186a31b2613c39f02ee308e0948d2c90a301a4428881118da078c0f38c6f18fa0e7c85643a1821e321406c8041098a2ec42f582350e721d047758819074231d43008c89098a1a7c3138d73047d0e8610d82ef04c90e6e76f8080802b043c6428c2701ce041c5c2810f190a042c6388c2318ea026c06c80d7002a3204615827f10a20bc463e839b0742497200ac10b18e2041c5c2810f190a039c06c8015186b15b4619c5b7190d30ae01b80d9095d309e2888513184b320c93e8c809847026c0bf81e505de3fcc42891c106f2145c63d8c7d183f322460ec42b1e89306e0bc817f182f05cc6364c1585ce4362459c56d176d05be0f981ef03d231b46378c7102de22cc5c24c118fba25c47338e55190217ac25e849a981b132c6424c058c863ec2600cc7b050631ca5fdc90d18e523b687988ed17d319e464141698fc61f947448edb02d2004c132487d8be221f25f1c071020e03925f0c1e705d620420c8c19118f52f7617482ef18f23dac63b4bd79ede2f4e2898515190224e464344cd88ba13325e8cf4f217d2f3e03a8f3f00fa31cc01d8221008600e47a78c7e872f31ec1cb8c6c979701c408281a31cf6083c63f927f07fe2f2c5e78c81190a112c28984b3004a2e9429b80e505ca0c1c1858c771e1631d25e7c4d71cee421c2bf4bcb899e42ac939857e979307940f18c6d18de06549414bc784320ba428980fb0a6e14c46438c83013a2f1c63881e90be245525e3c09d0a2601bc5cd8bc70fca3c3476d8f0f04c607cc0f7837918da05bc6374bc7889e2f0e2f8849891672e6c0378c7901f6010404087391dd622cc63a82e9043225841318c8906f214dc2988c87190643bc0f981ef18da42b463748b3973631e407d804101021d0c3fe87390fba143c5e185eb1222322429b8531190e320c04e89010ada31b40c992b525060e7c6378c7d03da22ca5e1c50f01f63d5464185311ec232225e0c1051ede2e145cd804117612ef60208d82976f05dc63649278a3e249c6434bb5886e31ea5d8c0f501012e9673d8c7f08963224004869f18f20a3c5c64ba398f20a4c63d4ba18be209925cdc4bb09662e1473d8c7e972f0aec18c4b93872e31ea5c6c5ed18fe08fc25a90af2102189a5c3d25d190125c61c88c7a89c701b43aa8ed70fe6005c271496d8136476a4a8c96112a1259e00b80ae92c7069c63d496181f60bdc25d898e924f14642898c83190a0294493467989ee31fa29dc0c50bde475c3c887cb0cf218bc3198c830a763a5a33cc4070d4217bc01282e91f8619e428b8523190a321c4b18007043e31dc1828927170a258404082690e820de43d78f210835258e35085ef05d209944b0c79110362154315495d8d4217bc1ec8955813602641f0cc7707ca31ba1ecc2e900da3b5c3a987a7042e087c40682b918ee19ec1ec83e50c5e0f8491a48af8bde24fc457453b8ff614ec4ad8f6f18e2078c0f4895492b714b403b85ef219631dc10f91d71d263bac15d873918e613dc63f902312a32e14486c29118f51fee2f780cd190a002464080770a5a1fec4ad8c7d12a2432c63b890d23ad256e0fa81ed12ab321c2c88c6e8ff7117429686a109ea18bc29f8fc3101a1fea4a8cc85061e1a842f780cd05d2096c4a88c6f03c607ac6388c6d12aa05d41bc8269121b24343c84955820a064414e49518bde03341f28c7723ae1e443fe8540927f000c0078ff8927702742888f64927314cc2db492b8a22248e7428c828fef0fe40f047b18f6231f40f6842f18dd1ec629780c501963f1c7d3869d0c5e190c29f87f718ed00262f684b90a26002424c8f0d0f61002625c851300121ec63fc893a8013005c00486a305da03ec3d88319057217b425c85130e7a1e2c0408265170a31d41428c73057631dc21c862f17ba1fa43fa893a8f6312e4289890d0f61244663c82ed01f612ec4c78c75122224761418c7a922331e425d851301f631cc02080810e8624363fe893a920b05d447ec19718f523e62898521190a322473e854b202923de47b8c71032205d247bc1e318de065c81848f1804a1a7c3508c8518f20bfc41a48ed8bea112c290849c868f1974197834691d732ac67d48e386d60a7a46fce5b154d236646c82bf0576324246ccc8d057a353246acd691879117e22f8568918f3d2404048b7916e373c1758dd2916f0b9c1788dda91670bac49640fd81ea03f476648af85ee3d92402c80505c119f6179867c91231bbc444c6831aad21a6369864108d516d62da90fd01c92196084925885472174151435f83f60132151c6510e2e1ad43428f310d7e00645ed91d0804b221c01282a306be188405286a711e90d7e151888910d20cbc1af840510c921a615180a31122360496b8868912322242cf802b1121229e13b829c90d3009443488f70c36252244bc0a501463ef244ac0a5014602841f886d50b35221e32f8886911343f448c4887890a48a2442c23523a50a8e49c80250c3a188c30b892b0546))) (q (q (ReplayFast.packedGroup 6 0x2640638035003e009c3a980d1101a3bbc340870b190e227443392a2913b07b408987679fba16e2393c12718de07b4203822f18ea04a406380330bf631dc4b6863b806a009c01686038a2e14846428c811e323eda2fdd151056d08be5c9822e8bf314844a88b85097617b4393422f825604a4019827f045e3204177c5fb0c061b5a117c12b025200cc13f84e1191217ac0938c6f018e12341178625170a17e417781ef190e14bc2948c83190a18ec48845f98a42044c07a8c850a4a14a46418c87089e12f444e849885df13843128b85191214842f580991e8d08be0958129006609fc2708c89004e00b4072822f170a25440848c84845f00b401380e501ce04ac094803304fe138464485210bd6049c6378099018e3d1c016802701ca078c6388f6f21ce2442063c03305ca0bbc2fc8c89177a09fc0638c6d025204ac27040c7805a0b94013822f0bf2322401982ef177a09fc34680e50d0617ac6778c81019e044c063858f0ece2e1425e818f02c605fc24d8c7b18e21f9c1418743178231ca0c7c18f18651d9e11f828b05120424047808d18e231e4642928b0d4a12e44c8458f91ca30ca063c02d05ca009c11785f9191200cc1778bbd04fe1a3407285eb19de320406780c70ece3a243f3873f191a12e424c8c51089e321c64185b90b1e16448314c8d990a3dbc0848c71170a05fc25e8084977b0bbc4ad8c7905d6323231dcc8104fe0a042f5863b18e62ef45c24cef85de33ac2fc8c8899d700d467545f98bf20bba675c60107112f0e013802d02123de23efc655203d08be177822f191217e61768c4a873f321c191cb9f19050bc6178816a845f0bbc172811300660c8c29585350a6e14c46428c81190e320c2fc827f06f212e41178c6d0ada2394178ce8b120108be01982ef05ca17e413f812702560e941cf8c7d045e0bc22fcc3230a6a32042988c83089e14dc643852b190a0bbc0678113006a007c013802d0bd612e424c87df0ede43a45cf84e1025e31ba191c02d05ca009c1778035003e43a4191869b09c317e48b44323806a0bbc1728113025615840978c6d09ea31bc641869b0bd6180464088a30b72321a177c2e5004e00b40198c7505ee0ba41778c8918f231dc5e180e509c20adc19190b489c331d41778c7705ea31f41f28bc305ee32242708bdd990e1dd660285610b71138663a82ef18ee0bdc6448643190618bc17a8c7d07ca31bc06781130b162e7c3ba87f309c12f0e63a82f7191214c464185351902113c29b8c87004e2f7464282ef18ee0bd463e80cf02260f946378b9f0ee23c3425c8bc297bb0bdc644852b17b930ae0fa88f7072631f25dbc5ef05ee09943c887fd185500a60198bb70bd600a41388c74805333ac07a8217005e00a417b8cef0136027463b8c8305f6088c2968c7317c603945c2810b18e209940bf8eeb0e723cfa677c2f70a2e03d410b8ed699d700bc01481f303ca07c46438c7118fa14cc5cc411b85ee15b42fa811a99cf145c290851d190a320464180a510690bc61788c76999f07c403580f50e72003440882f505d6312c63a49238bd618044168c808fb701043ecc28118e5013e174823f18e203dc29a81e500da133c3ed85eb0952420c855844908aa320c6438c7f21de1f6402747db85d203dc10c82650f123b6c3ed8ccf190e145489e809d1245333e29a895f094e31fc224804e998b0c04793419383263c1265bcedb0d79327e2678e8481f3008c04940f581ea03e464f46af8d5e153a457c2f7115d32ce265908298d313146344caf8c0232b62658e04995703dc0798c9f98e208fc5c2453b85da14ea648cd73190132364b88c7c98d314544964c5f8a42145c28e8c81190a320c629c4cb1d0931462b6849a989b18945c24c4b92b631e261ccb8518fa107c17580f1123a31cc0208ce705720aec63b82291cce395415b8c810bd6190c6c18c8292b70a1c63d453b8d420c6a135c077004a039486582e506120bfc63b8c7518f2026c10f826b04ca03cc8aa87910a761f2c2628fc3190a18cc4ad8c829857143c2938c85098a03d42a043898a6a12ba00ac2f319120b9c63c838900292f2e25e80cf018e0b9403a8025089e2f2c2f58e5504fe0dac63b803318e60b9c0208c7901021ce43ee849702ee31b42b680151cfa321a5e5c0c71b060104600487d897a21f25e3c17902ce07940d28c70974b042c7f04b8d98fe112c5c649518512002463c423f847e18961458c7a847f08fc3128bc71901189663a85f11cf631fc25a844b1796321c28f84990fca3b6c8eb8c77047e31ec148829318e6254463c423f9cf632246158c750bde068c5d28c73047e309c8a684b10f22206c3128c358dee15fa5d2c1a3020a01548718e81099e32145d28c8098571a845d14c2798e608fc8de4bc98962130c254845518fd2f1e26790bb004636a24a8c307014604140389299190a2f1c072426b804a17c42f78c811f2e322207dc30318ee026c17e8c790616322403582e501c603ec28b86a30eaa3ccc3e5876f0cf619fc319870b1906321c2dc85810b2231bc86381b0802707c4035837f12a23c3c78e878b002609aa4a8c00d001e45d2428c6a301f60b94184830518ea31dc4a88c7323ae3a445cb47638136087c8aa411b84d61d8c08d474b8d461d2a39dcc1b040517fe0f281e7074331b41cf8c7c8713026c3008c8100de) (ReplayFast.packedGroup 6 0x32145e9804301ea08bc24c8c7918ea1a94300892d0d7209dc46e4499927e3bc2117c16d18da01ac063803509320bf417f82fb18ea31f463b81f1013608bc78780f5190a133626584a6893305b463680c70226009c01680e5106a2f8c073810b190a2e14638817f03ca059c77a8e8900061cfc262807e8747256c63a438999d63222117c78b1f4a1af20f6c5330a5a321c2c58c82832f1dc43c5821f03270dfc131416d82da064c6448307061a049c77f419382da064c63c812705fe0bec77f4193832632040cb8c7502da038c01a8275095d064e0cb8c7503da2e14034812718de05b41848c7d060631dc655819301ae026406381130a421d4c60187af037a08bc20e841f18e23f9c63d422f995614ea0f6c16d032e31d4184830318ee31f411f8c71083e32ac3ca828518e5065e6558193024e31bc04c8197190e148c0f68b850bde32ac11742a7995617d4117d0f117f507e604284b1094d065e65580c7006a007c01981970a2e148428e8681190a320464185eb1f6e23cc26684b118fe2e143509023184e1ce43a08eeb0f5e206413483190c4e0de415c85d702ea31ec1e68258832f01b46558193024e31bc04c80c70ea61ebc0cb8c7d03da2e1411f8c710d4221220f6c193024e31bc04c80c702da038c01a81ed190217d415341ed895e129c2f581e389623d920cbccab12b9064e0b680e301ae049c637812b018e009c01680c5019a07bc0f181ed190e31c463e8e7d047e2e641848c89170a31e463a826b1902263c4b084b7190a31fc27b8fb082db00d4013802d045e31d40b680e501ce064c64481f919060e2464083a318e204345d28c79032e129c25887fa832f00b4013816d01ca0e8c6388f6f032632245d28c790d46145c073819718fa08bc63a812718de026424c83d88747064c644863b074512661c48c8103f2124664185eb24f90e8e0938c6f03c608bc63a8193191217bc1178c7500da049c6378099018e00b4013816d01ca039c3a9880d01a23bbc1c48c8103f2320c0c98c89032e31f408980350362160427a862f11e219ea1c4c193191200b4013816d01ca039c1178c75024e31bc06385f50a420e8c63881e307110e8e073823f1ede0ca65cd898f170907e60c98c890a3a136c016802702da0394073822f18ea049c637812b018e044c0fc8fb1190d064e0cb8c7d045e31d4093812b0252031c24c862f03261b5c32088691e3e31da0c9c16d09221a6434e8127025204ac0cb8c7d0932138c641802d004e03940738c6f018e044c1d18193083610741948c7906361ea43b78b9f17b9124609381290256065c63e849909c6320c2f5900509223202271c63f0c86064c36b4499805a009c0b680e501ce065c63e822f18ea04ac09480c71f4e1a5c2f590050d3a320432d854b22a632141bc8513097214fc7c18268892300b4013816d01ca039c1178c75024e31bc06385190712078c638823f1ede2e6c3908b8487130264153cef106f224120fcc06d013207bc0688eef173d064e1d1846a82db05b40cb8c7d045e049c09580f50b5e321429485250b3a07e45c280f301e231e46388431032507e663780f5190a14946418529190e162c2938c89047e0764304823f18e231d407a8c850a4e32042fa89e703f2258c4ce416d832e31f40b68c7b072623da0b6c50f045e31d4036812718de0264063801f01a21d4c7878eef1db63c341538c8902da14b42928c81190a17d44b3850f01b2126441684b1170a0654049416d824e31bc04c80c70a1e08bc63a806d01a23bbc1538c891e1e3c3406c8113003e320c5cf8c870a6614a46408c850bea113c7aa8499170a12c4482816d01250a9e0898388832f049c6378113032e180c77782a7071314dc298839e854f180c77781970b5e049c63781ed080e08bc63a8099025604a40638033071217ac8028c81054e31dc2fd84910c5e190c6438c830a3e162c27142a783da031c0898035043e25b48eb81b10a321e242c08c831e2613d431782a6892330142fd4389805a009c07286031dde065c2d7812718de07b41178c75022600d41c484910b12320c3d68fdd1d0516260938c6f03da180c77781130b1206c2248c1970b5e049c637822f18ea00d4095802d004e03941c486031dde044c643832318de12443d6c06d0c5e190c4838c7687130e246408513190a152c34c4603832e16bc0938c6f03da08bc63a806d013204ac09480c701a2180c28985111902320c802927c8c0700d4094812b032e049c63781ed0132031c1178c7500da16bc068802d004e143c07287ef190e1eb43c68407006632147b78f7718e231e420f831b0d3a180c640851919061a642f591d718ee190c2fd47ef8a2a147c6408603a00a30348a445af804e00b407380f501ca14ac6424197824e31bc0f68407045e31d409480c7004e00b40198c89032e039c07a80e5190a149c29485251902321c64185f50e16162c2d7882b0fde4214420862f0bf631da2d7c0f5190a14a464385251906162c064880b0b5d065e6448603032d1c9e8af849c832f049c6378099018e07b41178c7500da1a043a9880d032e321c2f7870b018e42143178726832f1a0401a8feb190231ec433819702e9219e1178c750bea049c6378099018e07b48dd46818a4214746124603991208bc63a806d024e00d4013802d0bd61c9c301862f0bd6322463781ed080e)) (q (ReplayFast.packedGroup 6 0x7ac04c80c9190201ac0638c7919560ebc3aa87e7054e14c429b852b1906321c6428323889e15b425c8496854f31e40b68c6d01a231d4153837f18fa0de40cb81a9006a007c013802d073e05b463681a90236322463c8197054e0de40688c7506fe31f463d8427190e00b401380e5195607ac063809900d60ebc799876f022645143218322884f00b401380e5006a007c8a28f45084e43a43ba83ee875f05b463680d118ea0a9c1bf8c7d06f231e40cb811b191206a40648c81006a007c013802d0a1e14640728c83228a190c1cfd0e908d50a9e63c819701a231d40648c8102da31b4013802d054e143c289892701ca3dbc5c2882f18e10a9e63c8cab023632240b68c6d03d602640648c81018e044c78e81f98ada321c0f1c5370b6d06ae0cb8cab01a231d40f181aa83db160487541e3819232040b68c6d004e00b4287851301ca32140848f6f170a21e463841979956046c64480d118ea05b463681eb019232040638113061a0c1c63e8c7706fe065c0fc81b10a3e16047928c868237034463a816d18da07ac0648c81018e17d429081ed023631e465581e306fe17f463e411b83da038c0648c8101a231d40b68c6d03d6044c17d82ff18ee31f410f837f023620f464387890ede1d9a0f6c0c91902034463a85f502da31b40898027005a07b407380f501ca32142948525190e228c64141ed8192320429080d118ea17d40b68c6d03d6026403580c70ea61d5476d87e703c607b463c82a7015e2e1400b8007093a058c76941ed82da31b40688c7518f60324640852103d6031c04c806b0ea63b6c2fa828d229a31ca0f1c0c9190214840b68c6d03d6031c04c80d118ea17d4778418f819232040b68c6d0226009c01680e701ea039464285290a4a321c5f28c8281a30324640816d18da044c013802d0066063c06880e701ea32ac6428c7905fa3d8c6628f7704fe14946448c8706f2320c2f68be481a306a40c781e302da31b40f580990192320406380d1191231ec1458b850bda3d1a068c09902da31b40f580c700d606a40c781e301a23a240648c81022600cc185827f06f2239464385370b1d078e0648c8102da009c01680330a1e148428f8c89190e0c2c13f80e506aa04c42b090ea831f06a40b680c903c60ebc64281a903da0c241cf816d18da03246408113004e00b4295924901ca31c464681090e722e143ae817f031d0ebe13b895b18f206a40f68309073e05b463681eb01320324640806b018e144c2fc875319121ebc352831b083a3d121cfc0c902da16bc0f141ab82da31b404c81eb0226031c77a817900d61d4c2228f330ede406420781ab18e210740de821083f305b4636809903d6044c0638ef502f201ac3a984451e661dbc7ec8f95037a406420e821118e107b60d480c9190205b46368027005a078c18585af03da143c28980e5190a3dbc646810f021231c439c8c79170a1d741d7817f06f230e20f6c16d019206a40f1830b0b5e17ac0b68c6d03d602640648c81018e31ec1458f471709078e90180a90c0a1b4409840c982da31b403580c70192138c2f584cd03c631d43008c8903f231bc04c81eb0bee1d4c3d7880d03da31f44ad8c790d4214ec204867e83db05b4636806b099a138c0f18c7503f231bc0f580c7013217dc3a9880d1e661dbc3008c890bd6044c01a801f004e00b447890e905de15840d8867b03da18bc74b85b9073d17de27181e318ea09d4013802d01ce03d40728527190907e6096812f05dd078e2fb8b8509c617ac064816d18da00d41bf81e318fa03140f981eb02be321c637853307ca31dc8eb8eeb0e7207e20f1c16d18da03241bf8c7d018e138c2f584cd0bfa0de463d81e318f218ee215841a83c7138c31d8535018e32ac26685eb0bee2e144b68c7702da31b4064837f18fa00d41f28c6f094e02640f1463b995613340b68c6d01920dfc63e895d191117f617f830518f231dc655896c8bef03240b68c6d0c76189427184cd02da31b411f8c7103ca18fc5e18c8501ea17ac63d8293052231e463990f112ba02646448c6f0bfa17dc3b5463f8bd60bfc13a830518f231d463b8cab0ec518ee63e837f0c4b189463a44cd899a2f4c64244cd806a143c266460398fa432c63b45fb82da31b4013802d1fa2043c63e8f6306fe31d2271c03509c612ba29fc0f50a7d16261f28c768a83031c72a8c77013624b2271c0c906f205b463680350066038c28785330a4e14d413f8c87190a322463a81f301ea12ac25884cf115e2e12064c16d18da01ac06380350192143c299852d0a4e14d46438c83190a32240f9809d01ea1d543fe84e3095612c434f8ecc89c703242998c8702da31b428781f30a4e321407a8113018e14b4641809d1dea05e403587550ffa14d464480d9003e128c0498b85098a08be34f8540819300d425384e31d121cfc2678b85019231d41178c7909920e268118c7e845f08bc17e8ce7071103262678b8509c63a2439f87651db612c4063859d0b1231e4064822e8b1312c40638589010116764388589800e098a271c16d18da138c0f98c3284d709ac64444e389c631f4258816d18da031c0898035004e00b40b384cf095e2e142f5817f1ae6132c6388c7b18fe32145cc804301ea2f4c63c84990d4a31d4496860107221ae446e44e3896205b463680c7006a07c425785eb099e2e146b984cb18fe) (q (ReplayFast.packedGroup 6 0xe5a00bceeb0fba02bc00b90ae82cb17142f3412f81e231c409781a518f504be07a8c8501e231c47828cab18f203c45da8c7081072e146558c7901ea321418082fd05f6322463a8c770bde475c3c887e701063204097844f08962fa2041cb8501e231c40418191018b004c0b8408381e231c46558c7901ea32146368c7b086e020c0bc8f04810732ac63c82fd18ea0bfc63e837f060232242f782fb18ee475c77587390f1a3a2407a8c85018a059c00280830962130c7f48c7e825f12f4857411b80ea245463b87410f5e1ce43f48069004a03947b1830b061231e46448c7d19561a8428e8d8f0a76103433e40d1821e3312064d1c118e9031e28785b68027032464080d118de004c28f8519190e10bc641401381a231bc0b68c6d018e044c013802d025e321c0b28013023632240cb853701ca05a46428f6f1f0204246388c79170a05fc5d44169802604bc643816902ca063c63a80c9190205b463680c702d631c40f281aa82d7004c08d8c89032e04bc643816902ca063c63a80c9190205b4636806b018e009c016823f22ba2e6c5c28c790e9e05ac3f287e71db61d0c2ce815f010905ae0648c81031e31d45cd802d004e046c644812f190e457463c823f170a1fac2f5816d18da031c0358165002605a40cb874f1202125c64180170f61046e009812f190e009c0688c6f02d631e47c08c85019232040c78c750bea05a40b2816d18da031c08d81e518e208fc194416b819232040c78c750bea04bc643801302d205940b68c6d018e009c016811b03ca31c411f9029170a2584642401382ca063c63a80c9190205b463680c702d606c464485f5002631f417f830518f231dc42891d7190a1e443f388ec82d7038c0b2818f18ea04bc64380c9190205b46368113018a03d46558c8518f217ec18082fb02d6322463b87650bea32da0d8c165031e31d40b68c6d018e044c186830718fa31dc0f8837f1e9505960c78c75025e321c0648c8102ca03d46558169190a31e407185fb06020bec2d88c8918ee17d435e91cb036105960648c8102da31b40c78c75025e321c0688c6f0226009c01681ed03ca07c40b28c7118fa08fc0f18b85085e322464185f5089e3aec8148c8512c220b463c87e321ce10c47448a25178e31ea0f6c18f18ea07b463e80c9190217c40c78c7501a231bc063896d0b1107b60648c8102da31b40c78c7506fe07b464481970be2031c0c78ef118e907b60f6818f18ea032464080c70bea3bc40978c8701a231bc013802d013a320c297859121d603920f6c12f190e034463780e303da02748d18c8283db063c63a816d18da01ac0638f0f0f1607b464483071daa31da0f6c0c91902031c2fa8268831f04bc643818f060631dc1858c890136031c17e8c79195605b4636806b061231f40f887550fe606c407185b88363034463780c9190216042c888411905063e0978c8701a231bc013802d031e322429b80e5037243aa0c7c18f03622e140648c8112b624420d8c0c912a232020c7c12f190e05a40688c6f019232040b68c6d00d6031c013802d190a40a42948c7103ca16c42c085910e9a320a0b4c027005a039c07a80e50a523212097c16918ea04bc6558c4a825f034463781ed031e0de4019816918ea0c2413f812f025a13841f28c77013632242f5816d18da07cc0648c810ada01ac0638113004e1f843aa85f90fce3214628883b0362320c945894118e1063e0b48c7503da0c240b68c6d03e60324640856d01a231bc0638113031e3c7404d8588831f032464085af031d07b60b48c7501923204013802d03da083407380f51956321463c8cc505fa063e64485ed031d083663e80c91902044c0b68c6d03da07cc2b680c71e3a065c644870b122507b60b48c7502da31b40f980c9190215b4063837912b631e463d8cab05160a0c0d88b8518e6010404087430a8224b43f385eb236506c614584bd170905a60b48c7103da31e40648c81064632242fa816d18da031c63d81b101e20a9a0d8c1f30ada046a0b4c323191207b463c80d118de0324640816d18da044c0d9816905fe31f41bf84110f9223920b4c1ed18f2042c0648c81064632242fa816d18da07cc2b680d118de031c01381b101ea063c642837f128231f463d8c83085620ec106817902d10c8e0f68c7902da31b40f980c9190215b40688c6f018e044c18085af032e1f8478e832302f20dfc6388c7d0862042c0d9820c832f03446378035032d0c8e0f68c79060216bc0b68c6d03e60324640856d018e044c3f0817f25160a9e1498b8483db32ac0d8c16d18da07cc0648c810ada031c0d5c5f10235065e04d809d18ee320c2988643037213d208dd02f23061272068c0c9190205b4636806b018e02640f580d118ea046c63c82a7195617ac0cb8c870ada147c3aa87e70e4d065e0d58c7d005a046c01382a701a205b40d49203019232040cb88f90c15065e016811b18f2065c0138cab064603940b68c6d03d6026403580c702263ccc3b781ed036106ae08d8c7901a231d40b68c6d06fe06aa08dc11b1912034463a816d18da07ac04c80c91902031c0898027005a0c042d7832301ca2f8c085810f170a31c4642817f0a2631ec77a837906fe307463e4323823632240b68c6d03d602640648c8100d6031c28785310a6e14ac3aa8c83190e32143f38322854f046c644816d18da) (ReplayFast.packedGroup 6 0x3b520b5c16d0236320429381e30bd612a4224816b1906322403b81b1031e432c63b8633018e137a0f1c16b1906322408d8c810a4e01dc0d8818f219631dc319800918ea087c00b82e91e0d06c60b58c83013a046c6408527018e01dc00b800918ea0ba465581b112da03d430141b1823632040b685eb1c0903d60638017001231d4174804f170a32ac03480131dae3bc4003837906fe3b4c07a8c6c831f31f429381f5186505b608d84cb190105ae08d8c8119660024610811b1d0a3202063c50f0236320403b8c5f1912031c64385150a36321464184cb1dfa420c345854e82c3004c0b5411b82c2033408d416b91fa05c20afc379002605e40af8c1682c3013c5c280171956002463a82e90be20832037c17900260584037411b802e002463a82e9009e2e14655811b0bd60834097c51f01f9046e00b800918ea013c5c285f1097a24bc3f5885301fb031c64340fb80d22044787892d0e9e1ce43c58007010a058c131406f82e231b2004c017061e013c5c2806f0616322408d8c85001224446404009801201bc00b811b190a0c0c63b82e51956013c5c284c5025e09d4639908301f90026037830b1912005c08d8c850d46145c1818c7701360c2463e82e501b601d4655804f170a004c258812f18e608840048c8102d6321c0b485eb04fa05dc63681f101f505ae0278b8500d2004c0fa8c69102200ec3fa81b0825f010415d821b1eb6020208dc06f060631dc1858c89002e32ac0278b850d42247463982a5025e18cc3d58c830e7a13dc1c440fd8442005c0278b8500de0c0c63b830b19120b9407180db00ea004c64186330236408c63f80630072115422d8c810c9e12f42f68275160d01be03a806f190a3bf4641816b01fa32020b5c06f190a01d4293816a81fb01bc642807501fa321c294816b804a039207ec06f190a01d400b804f170a0094072852b191217b4176885701bf03f463d406f80ea005c187804f170a009426280e501be063c6408009191201bc29b853104fe321c641837902da0e5c2b682f1120200143f387430105037e0278b85002e004c0f18c810c0214cc2968c89190e320c13b817701be05aa0f1c5eb009e2e1426280170d4a32ac0048c890a6e14c43468c8719063d543f28f0d0fce1ebc3fc8743109e02146388179042a1074944831d18ee0ae421c412f85ce2e5a07ecc2b01bf07cc6364017802e31e2041c4bb176101ce26080fd089a2ec433387390fae137a014cc1b18e1005e1d18017004a17bc2f88c8919020c0416e4017809e2e14014807300ea01dc636812f18ea320425e808301be235c1bf8c7d18f60a34639804101021ce400b8c1e81bf00a40278b8500ee320425e807518ea04bc1bc80c518e60a3463d4083809e2e140148077190212f403a8c7500e604bc41b808306f21bcc1d6828d18e6031613380410735020e63d80290106037c31d4083809e2e1403a8c7500ee3204039812f18da004c63e927905ea07c410691c10a2605e460d8c7b190a31c421b8f048053078c6448025009e2e140f7802918ea182417b81ed1ece039463b808305fe026c8eb8c7d0f163bac39c823f010a05e40628c6d03e20dfc62f8498847f013c5c284c318fe257c62f8be7190d00a60f781e3191200940278b851ec600a4640828118e604bc11f40f582f205ca014c50f05fa00940098835094a321407a803b044e09ec01440f5809e2e1417e8025106a3214262869f01ea231a0f7c1ef074508fe0278b85097a010428780131b06020464187390a5e1f74643849b18a20e5c45941ef83c63224012804f170a0bdc0f68f6701ca31dc04191d71dd61ce40f78c810a4208320f7c04f170a2f240278b850102010c7d48c7e83db0bdc012804f170a038c28781ed041a320441a85330a5a32146438c830d3e131449d8bb703de07d410f8c6f0b1231f2106c4bd0e4107b6027812f1709078e012804f170a03441808c8501ca03d4262850f0a6a14c429b8c811906321c7aa809d0fca3c343f38edb0e86360c0208c73050231d40278b8500262f9c43e808518fa0de460d841b086231c20d8c039032f115422e8c7f190612fc766419185da3c3a027cba3121a065c644802500e2013c64281090322149c0728c730c4a1a841728cab047e31c42f7821904ca3a4c3c582bb0f5631dc424830518f9065e0128071009e321408481910a4e0394655823f18e20c1c1868c7718fa107c486879518e506460278c850212009411f8c7100e232040c88197191214ac072830b060e0c3463a8c7718fa475c3c587ab0eda2fea0cbcc81009e3214350890d171a258c73741918212009403885f10bda31d4644830b1e4d013e3128013009e453c636404f85d232ac11f8c7103ca013c64085130972448a027c23f18e20794174806d0d4a32ac0c884cf12561d4c3d7884918fa31ec4ae82911912013c6394191813a327c641416f87ca31f2037c30f191214dc643821700de03d42878221045231cc63b82bb0ee6038c0b6816e831f31e43528cab0a6a14b46448c83031e08841148c7321ae31da0c7c52d190614cc6438535191209fc0b68c4d02d713140b5416d83e607d41d0416b80d20274176850f0e9505a64af84c518fe49f40218c8312b631e435280fc815f31e44b88c7d070a02bc2ff83791956004c1a890250f8e111439e8f03179e0e9463640af82fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31d44aa800f18f20584636800901ce013c5c280691da600ec002804300823bd463f8c7306f201ca001c04f170a000c63982190012039c00680070e723bac13180130f26004463c8c1518ee09940b08c6d12aa0f9413081eb18dd004e0018c730432001c39c8eeb04c6003400480e7009e2e14034815f12aa2042003c00318e6013c5c2804102c231b400480e700fa02040bf8c71098a3dba001c16118da002406a804f170a004c001817f18e23dbc014873902da31fc00387910f163b6c3f380170136027463b92b71905005e0278b8500120584636817f18e23dbc0b68c7f01ce01a4787913d00de321c4af8c8109763ebc041400780120584636804f170a000c0bf8c711ede00a439c816d18fe018c00387f5021631e400680e704ca098c2f5815f02c6005c640895d0d4a065c26491491911001e0278b8502da31fc00480d501a6004c10b80070072020c22a8c80805300340278b8502c231b4001800901ce01a477589551022057c0f58ed507c1000e006816118da0024073807f083a000c39f80c70f0231c40f2820280070024073804f170a01f403d80030051031e2168c7a80ff004463c800d02c231b4004804f170a255401481eb03ca31bc6388f6f00f61ce43a18eeb0ffa01fc640896119123d141bc8ed50b1101fe004816118da07946388f6f00fe1a9429f407f8012058463681e518e23dbc0f98c87009e2e14260895f18fd01ee004816118da07946388f6f03e6321c073804f170a20c40428c7f1736257c6404029802231e40b08c6d0012039c06c804f170a01a44088f0f1da62cc439c878b000e021413284b1092617ac2568c80802300344aa800f82c231b4004810b18e207940878c8501ce03640278b8500d2204476987390086021463f84bb192100360b08c6d0012039c0278b8518fa07c40068c79021631c40bf80c91896003600480e7009e2e14034816118da31f40f8800f1e1e1e2c4088739001a03640088c7f005231d41bf91c11de2167406f85eb00f6020c7d48c80805300340b08c6d18fa07c40278b8500d20024073800f10221ce40088c7f005200ec0208c7300e7088400480d701aa034c0278b85002609fc2f5803908ae11546418857190100a6006816118da31f40f8804f170a01a400480e7001e204439c80131da6306c63880fb1edd00460278b85008600a2007c00d18fa0584636800901aa004c04d809d0006003c63b8c83002231cc1118c0f18fe00a439c8eeb0326247463a40298012039c0278b85002605b403e8f6f00510046187804f046a0a640048c7d001a01cc6388f6f021a013c5c2809b18ee0044001830f01ce39542f586a5098a020439c87410fba1fa43d7881912460c6c3158c890d7219fc79588dc80e7013c5c2816118da07c400480e7002605fc20f8f3f0e7e1e0439d400d82c231b463e81f10012039c06a804f170a004c1bc807318ea031c04d809d001a31dc641822900fe31fc6078c7302363dbc638817f01e9046e04e8c8300120264637800d00060de40b08c6d01b203ec39c875d1ae63204472842f190d03ee0278b850012039c262808081eb059c7708f3e80ff031c006800306f2058463681f10012039c0278b8501ea31e4087810b190a31c4260817f046201fa07ac0c7001a0de40b08c6d03e200240278b8501ea3dbc638817f11de059a07ac00901ce013c5c284c101ea1d0c3fe8f7c81eb013c0b68b84818f0de40b08c6d03e20024073804f170a01a4408873901be031c0b68c7e81bf0024073804f170a01a46428f6f021e31c480c8c78818f058463681f1009e2e1400480e701aa034c0098c7b071a0e640638c730082131449640c784422f42039c16118da31f40f8800901ce013c5c291c106f205846368c7d03e2002407380d9009e2e140bf8c711ede042c63c807318fe35cc64084bb01f6000c0078ff110e101ce021816d098224b439c800f1dd6098a00bc00901ce06aa004c11b190203d4004853301be321a004c11b1902013c5c280f5001231b40f88c7d018e07ac63780a100ee07cc6438e7d04d500260b58c85018e046c6408077002e002463a82e9009e2e14009817702e20de40bc81b10e723bac76a826304d231dc00385eb014649f47d480e5190631fc1838073191106c60b58c85023632040278b85002e32ac0b6808518fe12c40c7c455094d03d60b58c85018e046c6408017001231d4174804f170a32ac07a8c7f00861304496893f013a124207ac1b118ee028c063811b190201dc00b800918ea0ba40278b85195601a422a80f51e1e0274641852d01ca0c1c644818f0bd624fc2588e84831f002463a85ef125d03d608d8c81031e129c0c7816b190a031c08d8c81002e002463a8cab0a6a14b46448c830d46027425585eb01ea0f6463e41b182d63214063811b1902005c0048c7505d2013c5c28cab00d2026c10f896d21ea3c3c2f5879b0e7a05b463f8455031e420c8a48c8322b232220c7c04f170a05ac642873d02da31fc08d84c9190105b602184c1176105ae063811b190201dc00b800918ea0ba40278b85195601a4293816b004a03941838c77013605b4787896d0e7a17ac8118e7118fd05b60b5811b190201dc293802501ca0c340c7416b823632042938077009e2e1400b800918ea32ac0d8818f219631dc0f185eb1ce231fc021816b0fda1cf43c5807d02be) (ReplayFast.packedGroup 6 0x14b40a18fee8c071c1c286460193ca277c2d289f48b5f028407242f38b5e296a173c2e71c420bcc70542e785ce0bb470a45ff812e027465145fd9cb215a22b0c5610abe00e22fdc0cd0a6240fa2fcc0d90b6d03ae0758c3a8bef0fdc1578f588beb384c5ae45d58372158409845b984322e822d8cdd7197a0af46ef45afa3d229b22d0d14316a516761f983e88b1f396c7318f228b132df45c1861116e915062368f388a7f00fc078818100f90dd6087854e86e70dd41b940e981e203a4658453b8d7e1424080850e8a5f0abc445452d876a42a2290c6d50ab6157458f80f48a2b3d4c64a45138d9e1b4c303450f8a12045c28244e3817e198c81b42f185e2108a26fc59f14c113364f5859f166912764f6859f166d10962128f2f0f9e1b0c8b2449b8a56153a24cc243049a00e224bc4b10101124621187cf0fa21ed4423904888e302f4032445f8e0e07bc028850c88bb093c922407786ae01da1cbc5530b4a15ba03bc579094e01dc06e814101ba1b540b790e8828305040a8803885cb0b941cb419385ea064a194c10f06510e2e331838a802b067c00a418b83163a5222dc531119d10c60188430883f196c20f41ef89ae07ba229c1cf044111363298fe28663194494d407180e20cc2225c3f921b911261aa8df0888b03b4780437b8dca0dea21bc01f101110c600e91f088571984876442786a6492a20fc717236110462c9909a8803115422f43e1901e3fea1ecc8e305390ee602f8ebe876f0ba45d0419d833a21921d9c7030a090ebe2c88e82874b466471943a38d961b4c10d43a182aa0514247439f831a0cd21cdc71d20850e6632e8e6c872f48c4015410da4f604340cb4395880a4b3a1c8c2ad07dd0e3629b8696871711ec62443898ab6059c6be4385863a39541f4437586ea2de43378b7e86eb19a43358b7686e72df45c1866717010ca629586ae821b14ac1fe881520a6043402743078c9a191c183869884c7098c46c8c8e8217042c10a432382c60e1a18ec30904fd0c6e2cf8a1a8607100c1dc42f18f9a0e0a172c65520ed0596329816485bb031c3689062854f136c19a42a59f1a3ef213ec05f053509ee0aa8567204d09ae0b385d51d5200840ad42698e2e114a133c47b2539098e05388d91a960b046b042618ada127211fc1dd00b2076a118cf7f1f4e0fa2114c5e11fc6171c81b4221824206ea10fc1390306498c75a421b9ffa12aa10bc3c720390046008875703f2188430d8b6883f31d5c0fc8b70841b024414f42038caa46920fcc5d70eae16820fac5d3018d07be0cf886483db195c15783f705c107ae2ad91ae83c74944919904b08e248ba0d8d1971d723c8a0d5c68310c5065e38d865d06661afa0c8c6871f9105de2f285e90da61c1c1ba416f890e15a20b6c3fb20dd05ae32a85470a19053e1a483b7029e0dca0b4c40104963fba0b3c0350046056a0b0c7030e0e10fa07ec0fd01c1057e6b68d2102fa310a097c3f30881046e23c850c82233a342db40fd8d9a1b541d540fb868647ca07ac403208d037e07b87a681ab3b04204884d16921f5433291a90841033e27584a108cd033632b82af0c99032e8958473019300e42e982b5018f13bc7f240af9bfa00e2042c6550cc600aa041c70300ff141403dc50b00e7040c060406f8cc62a62034c661049e474a027c30d01c900a60908934802f03dc0c8401580a63fb2009c3fb076500463488b9d0d262c4a006c2010d3214c43264009813e0fe405d90dc800b13a43ef40038006004463a800518fa0bac6254005802231d44ad801306f2004463a816118da013c5c2800d18e205fc00180cf0012039c63c811105da0b9c0028c8918ee320472a8bcb0bd6320c80d867880270584636804f170a0034638817f00060024073801318f20b9c175800518ee31f464084bd010a0f9439c8eed18dd004e0088c75000605846368009002631dc00a87d88027004c63e801118ea0584636804f170a0034638817f0012039c1f28c6f0fb63d32009c009021e32140088c7502c231b40278b85001a31c40bf8003019e032c07387db00fa1ce466791aa802331ec00182f518fa0bdc64482e918f23074001816118da013c5c2800d18e205fc00480e7002231cc79f87391dd60bd463e80cf01b20de41ca838b04ce21f42f58b868023000c174828d18f100360018009021631e41758c7d05ce31dc1768c8905d231d4067816118da013c5c280051902003439c81f918210036004810b18f20014640800305d231d45e08c00800b000c1758c7d05ce31dc1768c8905d231d44b88e66800700240018bd70006013c002800902220034641812f18a63202006c51b01f900160068003019a0584636800901ce035c0278b85021e042c6738c8518e23224002817f18ea31ec60e91c118f900360018379001a31d45e9816118da00240278b85190a3dbc0878c71105e31e2006c379025e3204066816118da0024073804f170a24746398005190a3dbc0878c7102fe03d478180af218e1ebc0068caf191100360048005190a043c63c8f6f18e21a84424816e800b04bc640804f170a145428b8c87191218040b44003800631d4006816118da00240278b85000a05fc63d8c7107224352007c34b1be90016002807b0e721e4c0b08c6d03d631bc006800318ea25540078c7907ca31dc600800784363052002c00d0006)) (q (ReplayFast.packedGroup 6 0x57494185750ae6168c363860d23e627921aecec1108a207c0a58025134e25d42cf89990d4e196c23c854709b615a428684270c62016433290550f6109f631389a313d6206c0fd81390e8638040c380f3200d061613b86f304f9023e044808f080e0614884849108461f444238e5f132e04e44f1418582961bcc13b888916a62c945b08e5f10fa2114332881f0c62136c353408f919a022413b802506ba01e40458775255e05740479109164a397c4258733030a26b2047c08904ee0094466835d01161dd4957808f029621f4344868b22690d76044814b0de609dc44483c122122c9413b86f30dbe397c797884510860c3c3da87ff05320ec411a835d0d8e0d0495786d702ba4a0c2b9848d115a3c6a1e0c8cd04ee009443c8b250de6009436f8e5f10861ffc1d886d707420382044c0890af20bae8bc8aca832b1564429408982960d2420383c10de609dc01282eb033e065404483ad106e10043ba440380660d4c7ea43a98a8e1ae21a4c3c104ee1bcc0128ef90752144c29a868b01ca1f7c04688a6829f0f0413b86f3107a00940a743198f560c62175c277114e0a6c1878235109d053e1a4814f091e20d211ec59f158d052e0a5861d0c262d5c0a5861d0c422bec0a5861d0af2100c59084250dbe18744d4862115a2397c0fd884b109a3cbc39987d50846101c1758849076a29a409c8e01030e08f411d8f74913b0d442098ea722ed21e636a877509024132201c879029618742bc89f104ee1bcc43e8665080521f613b86f3004a3c6c30386d1074213242b4440388062d2243cc14b0c3a2d921cbc5a50dbe39843ff91a70bda0e5a438c46d0a0921a60a38038825f104c09743b18de6154436886d5227e0ec4246815d0ae520f61aa920e8807101c13ec351080609720a5cb4f0c2e2d2c0a584251595052e58d827d169e052c5a94403a5060ec20a5c6171696397c42186f304ee20f420383510cf2163459a40278de6052c2018349004a009c1da82771fa9219e203867890af13542b44853a44a3e8a1dcc3b90ad121460ae92ae909f395c210484984ee0e9c3798841926205c241ecec1109a1f545a4883b8d42108213ecb4f105e185c5a58425105609f2212c413077645c213eca630c2e2d2c565827d078227ac4d1813903f6185c5a5827706a210942488315080e28bc957928322a109f65658a6304ee1bcc4f58351075a15e44d1821103f604e4684811f031609f40ad482b876a3a1c128816907ea0d4401286f304ee0eb421b836f091e3ff489f40138692004c415811f075920d689f8ffd235d20c62248fd4829f09440a7482f95ea20b63118b4e90571dc461b481587ee49da408c4ed0105085e0ab8216901f2bd430e8afa86370c6c4df48098d0641b23fdcaef0b4a2b9a3fcc40520111fd60b185a516bd1fce346868f01c9054e0fd821e80e3054c03847ef83f61d623f6c1310fd705bc01c4271a32e3ad411a813304e1193e1a5864e8bbb1d642ee87d08fd31dd41d647e7880220da138d0a1238618ea119c27104650b8620282e08fcb0a6c14b8057020f041c04947e3a506433a296c1570a5907ae36881ea8f37030428345fd866e1e6a00cc0190bf916be00c85ae8ac300642b043b980320ee2290c0190a41126600c8498828300640a043a180320e82086c01902191f7e00c8f70854b0064152427b803209ea247c019091d064600c81908013006400447dd80323bf23edc01917a11f6600c8c0e809f006402740af803202ba3ebc01925951f3600c92c88f93006470e47b180324b1a3d6c019209516d600c85b48f53006491d479b80323dca3cac01923fd0c8600c83208f2700644a041e38032078a221c0190885112e00c844a840b0064102478d80323a8a22bc01908ad105600c84148f0300645ca477580322e2a3b9c0191e311dc600c8b1e8edf0064874453d803214f23b6c01921951dae00c90288ecf00647bb4765803239fa072c01901c900e600c80388ec7006472c475da5060eaa3abc34b079a42621c9c39302e91d4e00c80bf2142467c938894103bd1d3e3318fd685c3198c05f82e084d319741344489803217142778fe5056a1d3c2b0848908991d3e00c84ef0b8a3f9415a90630e9618cc1ef848908ea4b1a3a6c4730193121c06446338032416427786511d3e152c31981910566192a3a5c01920c606e482c84ef0ca20f94152864b1cfa152c058c0b10a111cfe15792410199032e00c80cb090e44aa063c0c707ca418a063c65509de031c32585cb1f8d1c9e82c86d10e4d1cee2ac90648e4f13bc06383e50b311c8600c85611aaa00e2064c01920c606e406446e58dae1b0e00c8f8c8d7b07ec4c5436f80320dba357c0b30bed118e32a913288b30ab405f86af08b2118c80b46af80320fe4225803907ca441a068c0190cae17dc15780d10c951a7e08f81708d27308c0b846918696419a340c71b20f519fe0a9857e8cfb098c0bf887a8cf30fe48d0464f849603d2320c32f0c7518fe0998bac8c77101405f866305c50f260ab84030ad21b541b8434f88fe11320b6c2b507dd01de030925680eb156472e407187a20f240b6891f0daa1b3c369834f0af215ec31d8b1f00e201dc03a829d0c160ce4008463b87921b546be41fd95fa187c5b140f383fa3cbc07981868c6715142a585b48c4b197c8b941439d0a2c0a013c035004e) (ReplayFast.packedGroup 6 0x234125808d0dee19fc007408d846e18840ae801320561be442287b5011a08d41538e010266122c33285ab232e2a9a2d5cb491596102454a448b8486009412687631afa0cbc35c80251f6e18240d0c275035102360ae8013046e0fdc197865d0dee0b6c17182a9055a122c0d08689011a471c23985051e7216cc0c6408d804a02f43b1876f09c20394046829883430cbc1fb865d05b60ab417186b90b56156c2ef829f0a0606842b445df8a06067c2b445ab804a050405e8503003116a65ff8c43097a38ca245c3d700a20a7a11bcbbf02bb21fc015823723361edc3108013152a27ac565905d1e56057211bd19b0026188454a85eb14c618840ae8ecb0dc2364c37c884d0faa210c3df8e61046e071c7958aca81bf10242c780df10a911de2048cca846f0d0c4f089c3111e274c11b858f1e562e241ee8e9d0a4603dc2d5915481bf19cc72d884d0faa163c2918f2b07ba07a406f44278ee2003a1a0c5c70681102e2ef840a87831c7c4c8439781b20cfa1a0c475219907ae02d805f03c1005610281e08027004c1cb801503d611fc226817709160d0430b8a648683004c0f5847f02ee0e5c00a8a6883d700541cb801306820b540f590b923bd0d061da825320d2159c0bb42d585aa185c8f342d594aa186c539417784a605da00ac3970026005423f844d091642c429a40158026121423b86230c2e004c226801506822ba4586873716920b5420385a50cf22bc21a0c01308ee188c0f583c1216e15a411a83410266403c70086df15d90056009842708ee188c30b8397002a276485885a8884f11dc1cb8013084e11fc226848b0af2185c4d244278026121423b862300261bdc3004015889a009437985c304ee3b8c0f591af0782456c85a8427006a008c25280e500320c047a18015114d180632f8213219a170c38f4477802611dc2f2c485089911de0098477072e1b2429ac2670c4a08d483c447788ee12140094477872e11dc30d8b0f15d62c543378ec105aa21142d185a5103e2bcc19a84db22fd11de1cb86c90a6a11dc00985a913fa172632f8625253a05141dc45a9827215be7008235253914d61cb85350af226a20f1c0250cbe18940a281e28a6b11dc1cb8535002612141cb86c9002600942b7823504aa091c7008133003115be01285e50da2171c2e481410ad114d64da861b132111de1cb80130b86122c0f586c9235e0f0423b823520f215a2245cee30de609dc8ad85352526009483e8ef90915126e12a82470071122e2e186f322b6181c251848a82ef00942f281770b8e1724048448b8de64a4c34992ae8783170c3798025248e122c23b8ead0781125685a849a877320cc01285e10da21b2c1dc4397872e125400942fb856e0bec617449588f619642a38d7904ce11348c08c490ade3cb424a456f8cb2143224ac0c105a63822206c9ed03f62692205c5630dad0e5e61a80130cb2084a1a2d21d0b6d084e0128833090a18942f085c9028106a62a5854501c9061e19c8680826f036410940f39d52048a03cc621189d004e03c801316a603cc58d8e5f10860e5c8498b3481e701e45a980130c3618045658929124a00944f58631134607ec58d8e5f108a210c4268777072e1f5459a8423080e03cc53183b502d24074462877d0266051c0d49209039a10e405380ca81e707ec72f884d0faa108c206840b10961ccc42187ff108a1ed436e813923e604dc0c380f31c020d143638041218a24b424a85a90add20d63ef82988c6301e4009861b0af22bd20a5c5f90a1d004e03c8013169501e6009861316b6184c0098601106a18c40a5802500f229941da8e87203a357412289ed0122167c59b84eb0d4d01e656689a50db61be44258733108a1e7c03c89ed078a1c0c2a386a708f248f4768850d233e029c518802b128e13b427482a10f1a053c94f407983f604e40c385470d4e11e403c927d09b120d62bc863090570cbc15784828c63004c313c6130c422bda300c14b0b430fcc20991568b1b0ffc78445758cb61afa2b9c5a1166915c6135928e89231c6c0b086b6882f156436b44038e0e484a1e0c7630f910ec609c860086bb0ab416d43498e0e416a0a7c41901c9043623e80bd206d02460ac8868811335b40bf8c4280ab018c91c40278d5a0a62009c14b004e09dc379802507760ce40868dff114e0154009808908064afc2b8825881130eec19c88a71bfe015413b86f3004a20f41a4808d091e105c75780e4802701541dd82770de62334048801308060962013c6f7004e15fc0138089029e0a9e527862114c5023e52b862114e1009e044802710562962013c089011e009c0a586f304ee222441582a71e2d09f6935839e804f23343798277004a009c760887d10f2210c332858d1692219c52d408f811220ac536408981120bac0448ac1011e02241ad814b0de609dc4448acb159e3b044228843103e09f44e882a7873e49ac353427d919a09dc379802510fa21e4332858d05aa18c456181858b460a9a047cad50113022437b808f0afd057691f8b52811f02240a5808f1d8221343ea815d080e46145a4415d9d82212c39986db04ee06140ae89df132a04e48f981fb03060d04428415d9d82212c39988430ffe1b6c46684b102961bcc13b88890bd61a741d8827d06ba05741a892af0dae4a0c456415d8db61ffc13b86f31e36144c24692af0b1a))) (q (q (ReplayFast.packedGroup 6 0x1eb68bb84130f4b4a0c1d343cb879601c42bf43cb87960fec6ad444f82fa35aa1e5c071079615fa21fc43f089d1e063c087a4801b003432447a98c92192c05286c28eef4394233473f81ae083a01fc7fb15fd00f601f803d000510fe39b8776863b0a7418e843e8dbf436c2834377a1c6024c0ac8376874b0e9439f91b5188513e623986de826b04d41b743cb923e03ec6a983cb07f60d2c743901d1d36094412281470ace08840c2909709f213ac2ca85070bf20302391c91f0696407439186d30b9a173c3d2c09106e11e66542861115051e5630c89ae8eef2c2458a475796422d942d28b3a8e7f46342598c3c8e57461c71d47259c6e17c46fc44f989f2217419a47238aca1b5a227c72b162109866cf8da51b4234ec22782608e3f27342cf8a8c8e1b1974051809f100a0b7a26fc4df13910d7601b832f093219741fb835c8dbf04d41b846dd846a099a364c1fb13e11b1e741818c8d7b05540a287ac88af467c22b806e8c83092c3204693828a126206ac54701a90bf617e827e8d13465c31f8eb4815f091412880ae8d0320cc255467f838e1d6231fc2350c7d19e64f5905d159504d636a813480e30fec038467387ee1cfa2ffc0990bfd09ee2b2827a8c630474392460181a61ea2221c94f0885177e04f87d68453197c11445d981ee2f82065d0fd0195175644a87b085ef0bdc4c745c98f321f322e0d1b90f2902be0d980ae8a6b46dc4e3415d87ee4842038c3c702ba01c2290c663016e30621c3c023017a018481b434d88ce1b3430542f580a20b8a132cb3f0b3e27d20f1c54f0a0d0616048877106ed04d61a6809102de1e0207dc3c707f61b542ae855b06dd0236127832b053d01e607d808d00f218740098a9480f314d407d808d0c3a268c046861d0c2e03ec03c86e10df2210c531892512522d3458d83431d96336c025813503c501e603c80250a42023430e80fb0dc2396c4228843103e39844f5859f169a2d4c59a909524b606120f1c7bf02c63ac41c3821905ea09943c487230b82155439441778b9a1284236855f22cd03ee03c817703c603ea29ac57900f1023603c85790119033e5b9861316f502360468013153601e423c86e1011a1be442287b5019e14d42e48ecb160a1c542ec8b4e8b93023453440cf804a01e4067852182ae148407045358b56033a269c96520722532067c0cf01f605de03c847f02ed033e067808d13e1128e2478416819f02340098a9b0dc2033c046807909461be4425873315a22c840fd81630306167c23c813320e22cea067c08d019e27c21a3c59f1521033e0468347011a03ec1e38079004a167c59d84790ab241c40ac8147019e3a1a251c08d1351033e3b8848f019d08ce11987628923198c2868505017a02dc27384150f990d1e5a7861316ad03ee1a3808d00f2004c24886170c3a03ec2518d7914c9128e0098d79155614d2248c49114d228d411a823b04ce2d3a248ca9b1d9629a21a3c079071601e400983470c3a03ee5318a9513d640ac07d857913450d1e046807908f2004c3628346885727c42cf8b3a868f023400986f9108a1ed45a78a9b16ba29a41a185bb24cd0b6e95e80e484670ab411942438a561a5a046c079011a1724121832f068e151c24886a6848701e404685c9004a1bdc009865d065e17540cb92d108560b6c12682430946134c75484790dea048c00c45d58a8e01e22e4c0790a8e481c046832f0d4e415c012865d08f2143405b80e489a715e40ad803908de0062251c54700de0cbc24184918d72415c7bf448b918a28f4072442b865e1974034824f189210ac16d8e55032e134c14c42dba54a395416d420d8a8e0832219c4cb08cd0f066f68b36811b00ac03c808d0773196c2a384790d4e143493e87a485ab06e493a42a786b21752129c339053e0a741b5830b06121242046c02b0119084e05d8cdc841b11b425084d8811b01e404680250cb6151c23c86a70a1a1cb426c84a11d2e156483881590f02030480291ce8263106c1a583f51d0e40ec1f4408f87a20832046c0790a8e196c23c86a70a1a1cb426c84a31d2e41c42ac80591ef616dc092407980f2023437b8011011e037e12989ee80f3023c06f85c9011e023403c80df8cb612143129245028e0ee2059c4050366112c0ef8e8f03b604c40598433228e1db2047c48b054e203c2d582a7011a122c06f82d5011e1b8437b880f0cbe084c07d83c08917122c1538a4e8917122c17582a70b93023457a861315ed122e2ef85c90dba122a2efc5c90c260a9c57a45c98026023415385c90ade2a122e4ca1f150a477458042a7811a0a9c30d8a648b5712142e442eb8cba121462442a7854e0234175856f8dc2122e2428625026615ba175c61b00262a5a153c08d00f108de127863a81bf276430b89da811f004c5428617150d023604682370dee1d5c2bf408d846e01a411b808d0026203c5408bbf05d62bd419786e1011a08dc40786f9108a023c1a18ecb054e1764386408f811a203c34e82370572299c45c88b501be023a153c3f70cba00947658cdb046a04cc16d82e30ad20aa405b85030d721a2407241859f0a061431c4237811a08dc43f880e846f21fc04680130056466c540823705d62bfc3db8f2b0d7a275a11bc6e10df221143da8af5143a4674527408d90fe02320aec2531f5902360468621105d02360ae806902ba) (ReplayFast.packedGroup 6 0x8c43ab85310a6e00cc0dd40a7814e01c409883cf018a051c34383f5069648443288643056a009c72a87090d5a1aac0b585050a1e094423990d30baa32fa053c071018a19441fa802715561be44218e61108a1e7c0a3834b0d0e484432182b51caa0a8433287090d5a1aac0b585050a12143c11a825108e6029c86985d513a209941638f23141905ae14c872d0a11051e0628147004e0ee20a3c131079e01c40a383cd07ea0d2c158816b06da09148288427054e0f1a0b5c13100e2051c062816b004e0d2c1fa891f001e0674106829921f2159c7ef886e841b395417e419d870a1d5c41a416b8522264c0ce800e828f03143288131123e051c1b6824504a20a3435c801909ee192c15981a8828f0314328814682bb08841f74147801e0fd448f912702b21ea436182b50c8e13b40484027818a009c3208027028e00aa013c0c5028e01e409883cf06960fd448f8721004e092c197865d01be003c1718059075208cc048846f09c240141a684eb197d009e39080c5028e0d2c1fa80711092057434592112076003c32d87090fae009a0aec72100e20d2c0a383f510921824250807902620f34158891f079e05741b68771054e32fa0aec721018a114400781590182046e32d85470235051e062891f0262360434181ab056a1c84228815d001e051c09880c50d061c84408815d851a0ea20a3c15908de03040b540df855a0572062c0df018a01c441e807902620f3c1b983cd028e0574150820d16fe2de45b88ae515622e0c3718476841b04c41e780c5019e01c409883cf079a031441e814702ba0a8403c837306be0c7c1b2864f041a102454e420d8dc6332c3be820d0a290d965548b770dce11da18fcb6f16d62a942df92551db218da0aec24b069601c40ae831f1f110d7e03c8adf0c222b620a3c07906e6051c4dd8ae515622e0c02681fb0056280a0a3c147019e01e41b98365005618444db8aa906be27fa1b2c07915a50bf61369210856340c4844420d83f62802062c0c5026201c41e7839a818b04c4062836506d20a0c128836d107a1c841e68071123e3a6c818820d08ca18242508771054e06cc3048e9701ae030461084c90a0d083681d9210838313542c440c5907a00ac062414780f207043fd8b7114762a945ba8ad915123c8a062c071107a0fd41a5884902620f340078f99123e01e41e787210bd612c40a38159082e1b6410684070ff60fa41c68609094202441588c21099e132414c833f01ce1b7c26d82fd16ce1e042dd80c5225e19a45b140c584221c2c0628217842e27ca062cda71b3a2fe46a4837f01890bf603c872305f908360388721107a247c1fa834b109204c41e6800f028e056420b86d91f320f3c2b3820d05321cb426b84cf0a0e18242328e40841b084403c880510661b7c1f484db05420f0469f8d71041a353a1c6c4651c820e340ddc3350375105e24784170375212613a9242907b04c41e780710e3a0fd477b446f88de0242419d0d31ffd20be071827e9023055c0074805821e3ffc927833e8ff72b64552840916e91e065718409155d1d5e0718eb723f907060e08b7087831d5c3be83c119a22abc0b18b2c8efb26e43918ccb13651d5e59989bd02c62ad2391c9b9137619a44de472182620f3c1e6857e884f247c04884268d230cd453e45ed80ae024a2e6c0571cde47dc049458989ae1432098c3f50261052e42e814a826f04dc73c454f8a1a13e6839850a88cf43e419f810f0a1911960719293237d114e51285b6879317bc2f68dfa826304c427c83c902610fee06b80d90d310d362e6834c86e30c0419f42fd930e26b44c2858f135504c6759813085f70a7c17e829a819f033c2c4421783f62b4a106c5db0cf104c610b83711d0e0944125824500e215dc48f834b203a1d8c0a3820d09ae0a3c35c83fb02620bec18683e887f71b0c3418a74841b40747438245123e024410b8371049608341dc437186960dc40a38071042e15dc38e8e870496091448f80911dee04c407185b7037613ac19a43c780f232fa1e0cab106ef058c597413588e604d210bc91f1a8e085c1e38071069604c474380d706ee0c9c12283c1070a0a721e3c21700e20d2c743901d0262091412881470122035c07180c10376153c2b384eb0a0d0f0639186ef0afd0e5e071839686cf11cc4088708842f3a1c12282510f0201c41a58035042e1c842db853706f9085e01a81bb837642220eac59f145907065ba866916dd033e06786170c3a2db207dc3c10ead01c603880fa830b17440c240fb878e1a440ab80fb0826247c0a381c104a2092c12283c70f5a0a04229418589da3f9207dc21708ce0f2c2bb86f5028e0fec48f81c1048a0f1c0c2846f01f60d9c12582510efa105c232859510ba07523bec6e50ef9119e0a383fb123e070412283c7030a0f2c890846702ee32fa229c43d118a114c088873f0e420ada233c14707f6247c0e08245078e06141e584a101f611bc128848f08ce13b403c445388a610f23ebc7030e5a07bc26a850c87830f04308857287830f045ad47b78caa0032075c0eb1acd078e2768fc0813f027c05280d301ba078a0eac5050a0e1c0c33186df03a907061e38e86837f232c5d384b7037e000c3db81c119fd1f3632886be8f6f343425b8d0e89f321ac0ab84f88797085c1e5477d87f6088487b445388a61df23d8c2212469)) (q (ReplayFast.packedGroup 6 0xeec21e80fd025606260e7917682573a340b38f57095e3c5207ec3bb01fa0eec21e8171025606240704437886e05c2272d18b0afd138618686b689bf49c41a8913a837f25e40df8990899349f470286710a0912861008ce0893b11fc226816a893719649199181068200e20a0c4e506820504312432d89d60cb2244c2bf1c1511563ca898c88931bc438087032252474c2e1827722b6112422a849a890307ec4ef441986a21d741f544018de2053423282591d7a4882196c55f1e7221742ca411f8de6047a05cc167080100361a8903d20be106405c800d065a1aba23ec27708ed02e62e881b30d86126405c81ec888f1c0c3838446818b031419a407782aa01dc2b4447794664822237d283211d089e828816f044d03060aa80c088cf09dc9169283211e119637884638da21b544184459a5064242065c5590195114637882770b960d444184443a0221e32213c2770de6007c04584811faa0a6c36a922082930ffc1038148882f08ec518437187f60dc2158c55b056100be0178038880705bc1af43e180be096208fd1ed023e3f520acc65102b1013e3d4864d0a62013a1e6c29b053e09cc19f8e7525650e0e7ef850886fb0ab494f435389321f9c3ed42b188e60df42768776829b00cc1a9826f1fa900560a6801485571acc14f413f85560ac42a386f70afe029c15582b1027e0d3635583c4827f029c0ed807905560ac4218854b0a8a151c09f84f703621b441a6413f87f21954323864b147a081409f81490d850dbe1fc8655247a0dbc081437b8caa13b443842b1814e076c03c836f0caa48f415882aa86df195423984ed0a090ac68fa83f908621dbc1589210869702ec69340c5818a191a199c71d24610c7e27680388557076c37b871d063d076e007819683571524768419780f2188401280a70bae06ac0cb880f017e19541958d7509060aac23c927106da13b434941ab83561c6c43680a6835718842eb880f03b601e430e834514d21b1437c88430ffe0dbc0d591dd1535076e0538efb0c42175c2bc880e827f06cc09f81da863f0b9405342fd82aa4a02167c7630dc909962738506847b0144285423382123b420eac37d21920ad401c414982924a02004c3ff0da641ac2e985d10012112c73485d30ba21b4c32a859d0012191428541b18caa43243238a3d046506ae4bf8a0f145a0dec513410387c2112a065d05920c60ccc0dc8e770206032a053c00f0bae06ac1a5861d0c26009403c86f70d8a08f413280a705fa0d0c0ea83f7055e04f40c28235232e1ecc3df8ff70362033c24c8359076906c615c83430812482c5dd81b124de1cbc0f2866505da148c07b8863125e1e9a0eac61d03aa0c7c50241d58c26187416791dd03a90b3e2048343112627a44e2919d04760b3c3d9920b177606c4937872f0b7a1efc18981e50a4645541c142fd84ca18740d584de814f09940d5861d014d099631085d70356203c1a28078847b06ac30e8025069601e45268a7f13aa08f406391dd143106ae03c82fd0d06172c19881ab0406100c2a386b9061e105c38f842704ca482c11d83cc884f0bcc8b58a6c882f0d2c03c82fd0d06172c10189d088070d2c03c85cb0406188491b825b13a21c7c78b826506863a743e087b5233a287217ec025069601e431382fd0c26127217ec5470caa13bc06385411d3e1424287847d01ae434c080876f08060bf4908431f8b3e2d1a09ec3f7055e04f40f68185017a170475b831e87eb0abc90840c9819218ca1f0c2b50b810cce2ac874d1d3d065e38d8333032e49ec2a2854b0d0e1054221434b8c3a175c31080792336203c1a2842a85b7247c1e5866307c2247c1a583cb07fa150c2a4841505b5023e195808e87c3150424840c789de033433986d1018d0f3e157903d0bf642cc20a434589de195423c834506690f36514859f13810f0638d8462876b0abc431868f24210ea602f839b9f56056a1c6c5cb0f910c16328830502b10e1653189a313d6443454a437f8ca220221b7ca4123ba2aca1aed2c5091100be017835c86db10143a9436990263b121b3d0510fd909ee0a2827a86cb01ac3184015a2160052086c02302190d7e0078fa2869b15ec307434781461162063c74b018e1c9a18fc1010bbd003632b82af207e1fcc00643078da21af42b4416b86a20fcc20990a3087205aa17ec2b50ba902ce3b787630072159c05942b1856a1e32153c4ef01990a962778203060e0fec295850e84a3200c03c424b83e60f82112cf4f044909160d48402846713a40724225844a40020b4c6d10c8d04d609a8a8b0dd22aa209ac6eb0dda2caa048c44d00f1003e007852d07ea003c7f78245076a3b1c0b4834b01221ec4128891f0ac23a6c090836f09d6165409a85f910ba1e6a048c00f07ea05a47f78245076a0244763415d855e0572118c5cd0531083606980928377098c51f419da2c645ba060c48120e101ce81b805900e6030428280d91dd105ae3d283ea82b30644324414785021ada057c0af112d04c601c84f3054903d6233829e81bf1fcc86440c58a6e0c1a057c6d1244d029e1a389ce81230fd448f8159012219541b3407183f62702013d2871585003e03880df0496003c48f8091004e0d2c0628131079e1c840a386a680e3029c0388131079a0d2c48f80f502ae02bc8fd41478dea44ea053c02700e2051c053834b07ea) (q (ReplayFast.packedGroup 6 0x282a067c021252102365588197154500462c085b2801302341a884dd084a168400790a305660ad4209918b019e19540628207029200242258647068205ac1bd8010819f0eec209812502c210f404683bb06a2137421285a121460acc95d81e70c8e033c3b5850901fe06c20f3c16b07f606c2092d18b0026079c0928cbe83cf4aec19b835109ba023485182b30ece06c632a850e824b02341dd84250b420494067c6d10d96165444e408d877610942d090a3257645dc209918b083a116c126842f03d6023421d81e7036207e44018de91bc61c2c06741b1811a06c41dd835109ba45dc209825683f3003c144880300262d9c1058dbd188e010407881f901021d0440c826f06c218b2137cb510c221b02105c5230e1636cc61d81e903f2010407880810e822064105892d12a625ac308892e841719b433b862a83cf0de47138e3d1bce36ec0f382f9081e1f1c39e878b23d637dc1448803188a004c0fc8041077d02360d8917706a213741dd800f21460acc209808c83630d4426e800f082609bc1a884dd2146168422d8645066e06c20f5c24d21460ad495d917707e6082c0d987d904e610ec0f5844d025d09ce105835109ba003c209826f877a0312105d17706a213741dd800f21460acc209826f011b10f4139900d011a082c27485ae84e7428c15991771d42164c278846f041616ba137c3bb06a213748bb84130502095e1d38ea109e217f2126d0a30c7a44ca104c20901c9078e0aa8762819b171412b83f7018e0abc81f80cd03c617043b78f9d20be0f3c1da8e5d071908de581919509ee1132113c5cb06623a1470f4143828638fa106c01d041908962068acc84431f3441241bf8d922b420c5c3a10ad10626009813e82fb3104622858b17a9057638b83c481f703ec25a84c317e104be111800f04b1049632a82a70549047e1fb85c50a5e0abc12b81850b821dbc18683f4822708ec0078a4682030fec10a40fb9b8212f45f740f982160782070ca251cf1032e6898bf502fa3512049c9d703f62ae2043c4ad0956036407c4067817212aa032c0650afe1bc48e6806708a211f42338087023e1b4c41b85131c8a129494940878f8a1c1438186f1029a11942b487e508020d4c01a835523da4a0c165829d0b4e014473780d92429019e032857f0de203140338087012601442bf86f101ea1c02043c0670afe1bc403280870316014c0b387e8810f032c028857f08ca1bc42b48087051e0d442fb8224819715fc20080878afe11943f2856880cf0314032857f0de2021c0338093828a0d447ea406788ca024c20287e300cd024e8e68401052a11dc0858fff02021fda043c0650afe021c378869f22d9021e04380650afe1194378814d071205bc01c8775025e0eb4941905e810f01942bf84650126021c22c806780ce486a049c3a32435021e2d980c5042215fc378814d00ca11948e6838902de100c01c829514660bfc1b8833f021e021c01f80e080cb01948e6857e80cb01942bf86f104e609bc06286630e021c14065809305120a1417a40cb8afe1bc40658155028a159c26f803881970db482884870f19024e13b857f0de21c0438283890126159c2b280cb10ba03ec24c8e99025e04940ae40fb8cc609dc139829f0a420ca43ee84f900b20b340ad864b025d032e1c4857f0de2198c286805902b63e843ba905f025d024e13b857f071212ac06286f104de032c04985a901f6093424c8763003204bc28184f701a103ee13b84ab0b5209bc2bf86f10e021c14139829f0a420dd43ee80fb0ec6158c23840fb895616a42b482270a06034409740938422024a065c57f0de2032c2ac812f0fd5024e2d980fb007e311469181811315021e2d991e1010e0bcc1d88a7c810f1cac62240658afe1bc406287010e0601940288087012603d693f8e2c810f0194028857f0de21c0438180870127219489c408780ca01442bf86f10e021c0c13780930032143404384f8812709dc2bf8389018a084403280510de21c04381826f00ae39bc2b18093007214242fc8113025e13bc07a80fb0cf206244f8861113d906260fd89d081f703ec6dd40f594fa0622032c57f0de21c04381827304de031403280f507c2159c14f833f021e3b4207ac6f10e021c1413b8273079a100c01591fb08321b441f287b680cb09cc13780c50de21c04381806507c2159c07a40658de21c04382870304ee0e2425580c5042209cc1378065080606545858ebd0da240dc3db841907ca10dc47590a5037e25dc30f897280cb1bc413b84ab04e609bc14f833f0202043c2fc80650b52121c2b18039022604bc065803f188a348c6dd81810313348c66b91d51b7505ae2958698825f0d5475540c5825e0236062808d050a27ba046c0c509ca0eec04683bb093903f6195823680cb019400c40c5818a0eec07e82890f5904be1dd87ac81fb0eec27280c501fa104c1dd843d03120eec953843c81fb022c07e826f0256215a07ec4d50031031627283bb018a1bcc13b88a7029a0cac14d842704b103161dd80c50f5903866228dbb1bee38f471a80f105ed031607080fd04de13941dd841307e61064365827b07760cac0b591771ebe04bc38183390bfa088427880c484f705542b3814500720c9419b83bb0bfa1a7c24f917d04f61f7426c40e189ca0eec20983f308321b34070412b8d9a118a07ec41309ca) (ReplayFast.packedGroup 6 0xa9e01c876f25550a96052831e842f085c4d542a181ae3cda14ac2d703ad0a3e6058c070d462ff2144c2e908890a060b1898a84fb12ac2568037105d02e605c84a684ab184430a8afa848f35dc62e817f1b8501c64be8071142908de11b85111f3508de6e385191b95018e031835e8463384c5aa41858366061436186550b823d143244207801e0f5a101c33d040e465a0f3c3c3001e15dc03241cb846a41820d7c61115f502c626e80b082b3036c1824131912e0562094c129026105064438140826b2aac09a40058d1a00120b5c91f091505863cf888b05420b0a041c207241501ee57a848515ea17941ad865f02d6171c0b08f2d253a46040fa845d00f60b4c285407b8106197c03d907a82c32bd4540816b0cbe17a42e185e5040210fc365816106a2093c0e581af1c36004c1408b5907461c920d7c28d0506004c5ac821b035d072e57d81e70776072a0f3c79d0397004c55e8315144105ae8668af482c30d4437881611006102c226416193de0d443e2870520d61c0c919835b049e09540158e9b090a1d8c7d0412582d629a40b08a65024a01a41238a6282d705ac0e48a6a82d71c5c821812482c304940e58a6b02c2298c0b58615065e463c5274161839629ac092814314d218641c58a4e82871c5c0f34125846e0134534812514ca1864527404d8406292c0b08143009a293c0928a65039229ac5368717239a2914118827d061e29642498d850af6260213ec44d0ca213dc35f42318406292c0e48a6b02c229b48e68a450ca2050c2e286470cca3c8c42d8801009a0a8c527812514ca296457c833514b5080e1e0816082870494532804d149e1854531404d839229ac38b81610ca204948e6804d06720f4c35f84d704a501360e48a6b0afa47345228a6d02c2194438b8a4b20ee07245358535009a199420f412582c207245358143024a1bbc38b88910ca245ea092c231149629b40a181610b963564522812522d6080c17941438286298c0b0868314d2091e11b861f149d08de0e4857714d5050e0b0844d08f605840e48a6b028629a43418236828705840e48a6b100608c45258a6d0b96282c45e8315048e112452286e70286199413d42478dde0a0c1e18607148a19946094231839249cc535416182c229a453381c914d6091c522823124e6292c092873114d9091e0e48a6b0aee072453582470af60f0c45e8064848f072453588bd0462091c522827387861122123ca6d14ce058453481c914d608c493981250e62292a118ca6502c229a40e48a6b0c3215dc5274161805605820e4c1c914ca072e0e5861714d1072e0b080131e5a04fc53141c990fe0624531416180463c5a07fc0ff04760c54164816103960d8a0b0c7b50f9e07243ac40ff84761e843d1833d0fa619fc1b1408f86560f441fe80ff1f0e023c1f28cb903b601a484884cc811f0f44195843d0cc635d4047823081ff0cac8bb84130776058421e8d7501fe07441078579046302f485d829e816f0a3c05b84e7029d089e113928513ed089e30a861913f1044e0898a10844715e400d8577135507d601186c6803707d42bc89a900f2006c0c489a28037171400d41f580f215e41a7861d134507ae23f8090836315642cb9071244a3e3a0d3c683044d05ce895855920e2096483141518012076a0a5c14b0a36148c726414b9c96147472941478f8a051a098c38f02e504be5f8817b1789032682785e2805f036c06e869a8047003c0988351004643f406485590c6641c4382802f0cb60e7c097802100b248d42c8850a8263003c01180c920e21c6c38b812f00b20544029922510de0f5c155412fa1fa03242ac8633005e082c32d827d00fd032601790fd08e61564064820b0cb6003c1cf827d029502be01982d48047196c83b8131005e008c057835d244a04ba011c1b103d604c4017865b22c2069c01183af09ce07d43848273032907d6111828883d706c401782310a8a16da0d8c65b22c20e7a0d3c65b005e04c412382890ab20d040988255222a196c913876f093606e42cd83f109ce1f7c27081ea826306c405781a6816310542ce40af8cb613bc05782dd03ea192c0988687032206a405842318cb614ea0d3c295005e196c01590fd034e0cec19381a90a1d069e017865b00560a5487e8b8f0d6e1afc0d4830b052e0a64396850b034e08c2089c113154909ce0c680a50cb61b3c1f887df054a09cc42e86ba854b196c0f587df256106c60d884ef052b196c935916103190a2615b90a7185106c632d870907be400a017c02f0b6e0cbc32d83f721fa0a240d880bd051e00bc14a8f87243a06e42398498852b0a2487e81b1017a0a3c0dc865b055a0aa401c81a908e63ce2147c3f70b361b541c88560851349ac017d11b051244c488d85950abe06c405e802e83630fdc32d8509070606c40d44289818e003c0c642498d960922142c4850121096602c812103a6056a011c0370046096213dc4091db9051e1b5830b028d09ce29b8fa684df160427a42578e2e44620cfc19f24b1093638c82e4845f145c1174245846a200a105c73b0055081e11a825083f30c5490541eb8fbe09120dfc1bf1351079e3309040819b204c06641a5834a08420d8c2a905bd065e33187730426115a037c77300dd04c60dc813082d729a43088a6282930524529861114a1052630f861914dd04965258a69062a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe32c87171102121493685e10d6e050c017830700fd050638b829d028e0a7a09dc5450a7100be962802e817b3c8c5c4852308120d0c3ea87bd045a108421191971d3a03dc0f480bc82070fe4081411f8cbe427200fc01f1f65045600f877a821b007c2ec4017803e005a082c01f0e2503e600f8364819b007c77340c7803e494a05ec01f21e102de00f913c8157007c3f0409d803e1d5204dc01f1e1d026600f87a6812f085c0c48678812b21fc242845d028216ac1dc857e8123446438191d2811f26640fd8ac2811b0af41608dd48087010c8104073827614fa037c01f03ca04545f687e10ebe1d843a3877f01560c440ff405f86ee023202ec719213e017402f832b00de33a416c406f834604142bb90e280bf447c367918b0e3201740d18b9106564a9c0eb829503a20b4414b830908d501768c591210e320ff419583d9063a09b414e405b885a0842014c4850cbe17a4866844d0b560d040d88072803f007c009805b0052211400f8ec111c1016e01488451cb6007a014c00f003e004c02f823500ba00a402d841d0279017e037805f00ba1ed4014805b083a007c04a811f014e0272037c05f005201743da8813011d0176014800f003e062449485c520c208d43da879f00de465c009805c811f007c09f809c80df072400f4061801e049202ec0991135016e02e919b00c2007c02e805b129a004c0ed405b80c201bc00788c3003e004c12888dd046a093c02d88aa80df017400f818721be01bc03c801301220dfc27b8e710a0624bc7a882d680df094400f4061803e0174030801303b601bc05b801e80b7025c04d805a80df017434e801f0026076c3118617125e003c0478079012e026c401823500d202f403d806f114102f600f86171af224ba047c08f117d02de72f8908811f007c5348623012211ec45c406f84061e84163406180ba211440f806100de466c047409d91a6465c45f408f803e25340a884d280df003c42287b500de2304461868911b901be2d0893680c3017402f801f03b624a4030884500de1a7404a800f011e0334533408f811e0184422806f108a1ed405b809d11b502de34e8095019902760e59196811f007c030800f108a01bc1fe88431cc21b4c2e285c312d224bc64a840707d60da4441824f011e09645d6406f903e027404d86391285018600f81db108a207c04e809b00c218e44ab881f01364814497865f1af20f2c44287b50f3e0264037889a8133025c04d82c680c3007c0ed88450f6a1e7c04b809b00c2236c4a588a9001e299c75a863f058d018603088a480df465c44c4061803e076c422879f012e026c1638235100624a202ec01f00260b8c464801f00f2025c04d8061113e017447485c504061e840e582c680c3007c03c809500c2047c4744061827e007a02fc013003d00a603c801f803e0b74473401f8052007c4524029927a15ec02f8873001e049401481fb127a026404b8139039a1de419e910d126e4734468405f8052025c04d90450f461f4c3f7887280bb025c04d90c280b73e2c8cb401f803e00a42cf8916805300a4446401f9286016c2ac805d127a0fdc82182dd012a026404b8033003e00d41ac81b90baa422405b86ff1935017602f893d20860fdc331908705ba025404e809b017a24dc02e82a70b9216441f2908d259a385c0378061125d02f6239832c80bf0fdc49e9087226216542758937012a017c36c86e3125e01be02e876f0945017e2ca9131126613ac49e83f7210e027404d8cd1080e172402ec0bd0cc615dc91284870c02153a02dc095018d00a649e82dd0052003c84988e70af6245c468894308120494481887306861fd2014c05f005601bc15a83510de20254014878d006a0b3a014c02900be00ac04a805d00b60594068c57b03cd00a6014806f147a017c01583f9013a025c0f081df0786334c31e8793247900a684980d10786026404e80971b1600a466940d180be00ac03782b5012a19140f1921a80df424c1e1809d0136383c9308e111286245c2d2890280c319ac333896880bf424c05f8405210e01bc93080bf21261014843806f010a026404b809b00be326465287f903be0abc154845b1d2e0e1c6538ca1068e018420d8ee5193a322c385856d1225018604c80972436326c774819b1449017e17280bf012e026c02f83e50dfe330a02fc37d036602fc8498405210e01bc1b4808500be035c0718a3d02d60b8424187d90eb60c0415688150219017e0d980bf21261014843806f010a02540cb805f233e115c1a5806100ae18ec0f680f91d2e0f5404b8cd70b5200fa02fc0950366065c202908700de0b9404284f70a4a1f74119836d058618ec24185f700be0f9c2718ee9082244ec90d86ef0df60f62037c369010a025404e80970136142466485ff01a20aa41f2824300de33646728e7319c61c2c4b788ff0c3e255a171c00f11610b7616e893d122e0b8c1ff859f11190b8e48b90970b3e021444642dd927a0b742bd887285bb05e4007918b07e61c6404e809b024a250c46884590e12240c0b182dd111a195488689330f72196c4118639126d0b7604c8097036e497c27f8c8a85af027404b8fb919810b5651e81a885a70ce438d8574859b219473785688387028c05280db01ba070a164c32105550ab605f82ac8587043c33184f8855b13e48cf40cb833a032a155cf3505c5) (ReplayFast.packedGroup 6 0x1c6404e400d801e0494006857b001103263e283c30aee1a54032409981a20022041c619007d003604c8083151a2cfc006809900122cd40178b3b062a1cc40fc824516710266006823b167e023c59d81f9151a002448c85d703cd023e004815d011d009e1a184090e5d00365148099083a023c58b800d151a009c1a18eb10f821f0c3da87d104e10036004841d011e28a4202919303ce00345144099967e026404780c90c5e00aa064c99f019217944cd40c9813225ec11d8009011e0fe484389a103f218444c1899d0de20d441e182770b9620c204cc009011e0e544d0836901a2266a041c01b001215ec48d81e70011006e2d5808e8013023c0048f2d166a2cf409f8013167900361b4808e80132cf403c8b3d001e006c0048b4314c20034516801323ba2a42006c0091242023c006800900362d0c09f8b3c80132cf400d8009002618745628a8f167e1b8420480831456430481987d081072cf400980090132006c0078009167a08d430e8ac5167e2cf436d80130c3a2a3c52e84090126465a00dc009167a006c0418ac680372cf400d80c900262a42064cb3d0107188c1a7803e80372cfc1bc8b3d0ca61714064808f001e0024204801b14c2080c3e8885b08463c8c0fb866516060fe4765823502ca050c27e81dc8037102459e86e1011e0da400786170036020c5048a5f218209ec3f887cf0cca08d40b0401b967a023c1b4800f062a2824101885b0d423c8a004c01b00122cf404783ff01aa05445a08617043a2d0a06ac0791679006e59e8079167a10940ed800906fe2d0c0078a5d151e2cfc36d8623007e1be442288430f6a1ffc59e801b08f22c642b98b051d49002659e808f001e002479680ff14c1002600480d51679002659e808f1e5a03f4004814881fb023c07e802a81ff003c30b887f14bd03961fc8351029e0fa415980e4816f187c01f40a78a864b0a04ec2e5011f003c78b80a7013a47344f28a8d027a02dc0478b3f01fe2a4c53e883e827b15ec05340ff816e2742053ccbf050a004c053409d813a03fc05b8ac3001e04944f28b3f152615ec4cc40ff81fe1c7a04ec3c7016e03fc09e8a91168a179404e413d816e04f45648a7b01aa027209ecb3f151a2cf405b800f013a049404188bb062a28a207fc9e5016e274421580ff166a004c59e80d18c3e034207fc013085603fc5148919167a2cfc0b68407027a09cc59b413d816e04f428a416d86a2454475086f107860eaa07fc00f024a02dc59e89d101fe2cd42bb865f090a00fc8948619166d04f62bd808e81a315dc01f40b781a232fc00980b681a3462c05bc0b7014e034406ac62301a9034606880b7014f029c59a40b7816e32fa068c0b7197e034409e81498ade2a4209ec3c100f103560f5803e81a3003c78b40b78af62c5c38c800f024a27945468999068644340b187b3043e1efc0fb8eb1080e0fcc934409d86f2029c565809d06f2029c5a9409d813a02dc1ee409d81a2102403c862f1cb6163c42a8f2b10861a8417681e90a4603dc3df809d0cf502de3e888471cb502763e5880d013a02dc036838081a30de4053861b007e185c06a8b4e813304f403c40938f661ed473087cf10761c3a03dc0f703d2026202ec6190c462d62026c663017e13ac236850a807f013457b805d007e201c57a403f91ea00fc0b685d701a100fe0b6807b24e62ae457f816d150200fc4eb800f024a2a4c0cd403f9502102400781250686024c5af85a3121e00fa049c16d0af60a04573407b95ee013657f8189009a287403d804d0292024c1b4825515e9024e02e816d15f6462455c816d08121454049819b8af6262a03dc04d00f6052602e816d0e2e209c83f83f900460c6a03dc25500f501360c4814915f60134308807a8313003c5274149809a05b48e68a80809b01340a48af5035e466c55c404d82922bd400782b90c222bec0c48f2310b21ed48ce804c831305b40a48af50c222bec2bd898b0e2e102402e86650bde1adc18784210fa21f0c1c0816315cd0526371816d005e2bec3358149062a09ea0a4cab902da017489686cb0e6901760b6805d15f61c1c843405d801e0174381818880bb05240cd8149148601740a48a4914ae1cc418a8663140d066e32a8a6682930524331819b1446017455f870303462bec07f82e513b9068e383908702d9066e02e87030336068c0c48a78834701740cd865b15f6195455d86690b76198c50983430dce46743dc87b3104639843948635249a15442c384db0b46165455b419b82da1c1c0cd908715f5066e3318a1d0e0608ec07f81f903120b944e541898f8a05b20b5c3c300c90176383919b15f605b4939805d0cbe2bd46ad8611160d052632f8af480bb18bc0c483cb0e0e05b493983d3233644b457d86cf0db21cdc02e865f15ea1e640a48255161a287c90c816a8313462c0b6c16d15ea2bf409f801315f9061e1fc83e905aa0dba0b6c28515f905ae410885b0a99028e05180a51fc9051e1ab816c828702840d986c307f2194c2f3818508ea0ad41f2844a82832cbc3088b28805f00bc38b865917b617e442e876480ff318c6bd817f1b9100be32c802f00fe0a3447d407f8e2e0924380402f8e2e00bc32c86bf03de1892017c6590e2e1afc01784cb068221fc767402f805e029432c8717110205041ea86bf09ee1964919800f028646043b180290ad1)) (q (ReplayFast.packedGroup 6 0x2c602e802f098e009428088170351017602e8485001a1344058405d8046009401781a100b9054636882c480bb131c017834d0c1100be017801900b900be0a8854702a21c5c017815506f2003c2bd8e6f02ba055c4d181251636058c0ac8adb02a60f144fd415995962a4c1e289ea82af028c58e8b5b159a04944d28a9302c627b45dd8399082d054600c848509ee14040a887190ac61c2442e83ff00b6167c0094151803212140a8815902aa054424280191eba13dc2b1857b10ba055c02d85530b4a217c4d4415995ba028c56b4157963a028c593415582a205640aa8485154600dc0ab4159a39a05620aec3d304a505660178a9502ae151c0514157952e0556012857b090a079a0a8c019010602dc2428b4a81273ad4204809280bb121402e414f8a521ac20a4c09700b5051607e818c814f12c4053403f896600fa0a1c4b9007d050625b803e827f12ec01f413d898200fa09dc4c5007d04d625e803e823f12fc01f411b896a00fa089c4c3007d0446249803e8013166400441038b36002207fc4e7001103f6277800881f713c400440f789e60022068c1b9001103160db8008817b157c00440b38ba20ac204ac02f012902be06b8158803f01ac00f408d81a2023466382bb19990236046848880bb00fc05986150019008e00c803f0046031405e887f00b9008e057800d004603ce00c80b081cb03ec01f40df83ea4b5206ac19f0ad100de30a803681a3375465d82bd1bb9013e068800f009d0346011882b015d013e02780c5804602ba027c2eb0cba101438680bf00460f142d9818d24e20e0c155804e8183243c004400d801a2d4205ec00d16c502ce0068b58816300340fe40af801a32fa053c00d0c51028e30a803e8137165c0044099836a002204bc5590011022e2e580a301ae0acc06f4081a0e2002203cc18b0dad013e239804e80bf13a4342813a80b7165400440558c1a0022027c4870165013602a82990ac60d7a01dcbd90b16315a009c227007d003600c8013001900de01f80198aee0062014c6ed06450066014803b0032055c01b401988f202140d59229013215a482886d10aba013400c804f017e00ac053810303aa10547a2404fa45240dc08182b5009d013623c85690daa414404281ab07f215e410980bb2502150c81b81df0b5e085415980b0806f11e401d8085245200a40a28155006e078c01c804d017e00ac276837b0d8610ca026c03b08f202149148029006e05540a2850b054a08a40158197010a0fe451e82e10eb60b7a01bc15508f202140d5922907f2026401b804d206e029c08182b5028e10540c2404d87f202fc0e98147005500ee0148cbf08f200a404c813f00f211342664029804615e423c9071005235e4849809b00764894007839a80770d1403c847920e215e484983450136026411180291af2025c1f980af001e056c02c804d017a022c14c82750d2e10e414f803b02ea43f425880c1041e016c3b980e71646017c1318a3680bf107402f8163022622dc14780810e821d0c3d787fd018a377c1178de0818b0c5c35285b0818303145a880c11a7236746ca86a100bd031633e8a3681830d842ed82470d4235946d6817f186102f604d9093005235e41a2847920e215e487e809921f201342fe8097840e025c1088db51b2e176c03c8b508137424c014817708f241c42bc90fd0cc6026c1fe82db092215242a180c1082a46446ba404d8a860992014c029009a02fc105404d8052046c105802908f2467c02683328053026437a8345001e11e4838857921fa0e2406780d50052499433180f3038212646ba820705f500a623c8579068a026437a80d50236003c8388223026a04cc0ba85590052065413586d721220f9c05e81f702223d7c19a84db018a1be409f88450f6a0e12062cb59028203440b180c5037502f604c86f50ab215e423c9071068a003c014826b0dae42441f385710116065406a811b0402088c0ba807916b20dcc0a080d1017a058c64b8d51057e28da014c4790af203540079071023e00a42a185b681ab003c8388259212103465588611154903160b181830ed21ed440f8eb5224a299a060c55908f241c42bc84fb0b36003c12c404d817e0ff433184792452150c838804d018205141648038817b30b46d5817f1ac50266009809881371c748204099813611e404c9229017a029c0d580e4817b026c00784790af205cc2bb8cbe813711e404c92290aee003c04d90410af2031405e80bf02361c7205ec00f08f20264914809b0af203142bb9041071202f438e409b8af215dc04d802b197d02f60fa86a6813715dc0078479013248a406280230056085c535857708f241c40998559146e2d8c2bb80bd01361f3c3ac8ad2813715dc3da83630dba2d4204cc00f0aee197c33186550cb6026404d857916a2049400790fd018a1564015809716c628dc05ec23b0bba2b4a04dc0990aee1c0c1728cbe8133195403c408f80a2438c084811e8037149c05c400d850a04fc006801b1595012e911835e80372d4c54a800f0812298c1a1801b1e56336c6858843109a05ec73087bf19b63b2c02583430dc23fdc3ea8f2b0b1e102442a8e65017a0f7474e852305da07a42f9825f01ee026c07c871480373b0446f400d83b600fc8cd882c8013006c004800d0132023c56340998012003404c8ac4813b0e9401f40098012) (ReplayFast.packedGroup 6 0x17c42dc87911036029c2ed84d51a51000e002800d0516345c1488d150432010468c82e907aa014400180ed05823a4c698804325720edc2f590e51a55010e02382c10f121e2c3c187ab048202dc3c34041800a00341e183d502ea33cc0028013001a0a1c68b828d1a2a086402087391dd6064c69283c321a101060028013009200341498bb3051a345402083c307aa125c021807d004234a40c78a2500af05d4065404980260014006829317660f54078810b1a2501160098396807b004c229403580260852006c0050aee00142bd803500b6017401e8e33006a348400680390092014402b85ed1cf6041c66a80e70bf236e470c8045038a38ec02a851f134a4a0c088806f1ad901760028013006a1bbc12b805d0e02012424280851c6600e40288e7b01ea05546dc405d806a016e0408049801a026c03b4035800a00d42b3803d1d0a1bbc1d98700807b3a1400690ab0d2238ea01ace330236159c715400d807a006401a815f00923a142b3800c8093004c0248db9006a00f40af8179042228942b2805b039e3ec201ac013009236e401e8c43003205e40b88035144a129c04c4049807a310c0bc818101121a7c690403d800a15dc002800f02f2014466a80e301f6017469085671c5601242b28053020e386492c80e701b208346b6806b1b7216dc08d8e3b1c6612b405c8e850dde01e40de81491c7200f4056851b07c61d140868e2481f70014009817925061a7c0718db90aee0834028817503ce07648e68273037e020c11240e3802605e493f40bf81b2038c29480be810b402c04240c5812e0314060908b020501a6002857b000a004c0348b25001e049456a89ad239a2a7c0b18153210e0fe44fa4069801e2d9403480b716a501a62d5801313ea2b5407b8013000a049488480fb135a04e45928b5b16ca251407e87bb0f6a1ccc3e781830eb2058c51c8a9f00d205aa07ec005128a443454f827302d503ee0418b6481ef15ec00240f38786001205ed1cd000902d62d289de802700141e98005017a004c2809188802702f424280f3000a466c2bb83cb24e602f42b380b50af603a40098139024903ce1698005017a12142bd857724e603cc4d880a3136903ce05b8454817f1f740a440bd800a0f4c05f80bd088e462205ec005225a1b342bb857b066e02f492c8568817b001489686cd0ad200140798429231602f41e99273016a15dc1e5857b0e32033c17d8f91075103ce00280bf017a44b436586cd24e60f4c8c580b50aee0f2c2bd871908821c1c2b485e1019e0ea417d40bf800a02d42bd8f5f000a15ec05a873f225a1b3493983d3231615dc3a883d8817b1d3c00240bb8226046c630403b8276047c0a18c54802b02ec01d80bd022600545ef40bd9c8e162c6c8403b8276047c01d40bb817604ec08f8c5a817731ac0898e48816b093400240b3807230fc04cc039013102be1fb83f900e1026e53b89ac813304ec719408b8236044c61f407f8222169403f40859d0a052203bc0111c75017e2db80fd0291016e2b281cf007a016a027c13f089e347a01fc17d027e38d46c4858b1c6100e609a81431885008e01f813d187d001600280228057031404d4021976604d4695401598ce162c635400d9c56310c0a08e32800b16ac00c800d05ca021438e8039009e00ac00880050992017c0428019001a0b9438e804f00ee00ac1fc80150042174c0a382b5030a48ac04c8130802b0064027802b000a02cc00682e5010a1c7403b83f908861e342bf86d10daa02ec0c380af0029001600c800d05ca021438e804f00ee00ac1fc80050116360419882b509da1e342bf820505f90036006881d01e5026605a80150afd00e6062803880ef10c40d681c3005500e601c80a501a6036c06e85b5024100e6027802b00ee00e407d8121020614dc0b4407787f228f41f783ed0da64b0201cc04f005602f41fc814700ee08fc225876f00720fbc04c85f90ed901de027802b041201da05ec0bd01ee040a03bc3f9226e031404b8103028e01dc07b878c809f013c05f403d807a38e2090c0c5001103be0908f40809f48c438b804e817f006405f83330b1a15fa076c0ef01da3462074c0e91a3a19c468f813502862eac69081090bd903a608f811b1a42381468f40c98192371c09a8bf48193050c09d8bf0816304ec0a1812e80bb35b40bd8db8807b38ec2c58d8c805f121402e803d0af600bc8c58303019100be263805d007a121c058857b005e009407486d30b9e123c1d0817503660d9a074c05d007a121c058802f0dde0094302860b045649cc1a680e8811b21ec09a808c81d315ec23986d7007204b4091857701c2140c0ec40b1805e017437780250ec6131c7cf403d80322174263805d005e00f4280857b0422448421a9096807b00f402e802f0dde02c42bd805c816344b40588154807b017401786ef01d244b401e40e980ba049c02a84f701d1049e2bd8e6e81d3057407481351b8a162c6c340e9979a162c5f9403d898e017401786ef016204dc27b85010a0601d40ac814f1e82049c09681210dae172c2bd8e6f02aa1254304803d0e121bfc6db813517d500f60ae92a10e0a0fdc1ef83db0e02012c0a5813501d20a1c01e414b8b0a2fca01ec135007a02346a0814b1b7e32c417381f11de505765fb81351b91056603a84f710ba016a0abc0d10a79055633c80b7037d))) (q (q (ReplayFast.packedGroup 6 0x7e0118e4f0276318a00bc5ed01a9002e00580270195002e06480b10339000600c8021000219ac005801701462a8a00bc001004219ac005866f0bca2ab2005c09500420004337800b01462a82005c0210cca024c2f5865101f61ad435b800b0072380c3858016800300040304017825e0f22000c0370001002e29390830952118432340018016000403c400b800219ac337809500b6002c3d987bf068603dc02e80890bde00a2005c245232d00062f58001012a002c8cb82351006053a005c3430f660cf43df80651d39000600083430cea19ac33b86e30cca012403685f304be015c79e8065067a20a48cb8eb50472002c8b580170ad607cc08e801f0aae092a00bd16b0ad6168c2a88a9313c2160c015400b8002199437186770cd619d40248065067a465c11c806d0be6097c02b8f3d068620a408e85511d6a0c3c1898017107e168c0f9856b0b0602ac0158a93001627e200bc1e51e5203e400b40658dc619dc33a800100da17cc12f80571e7a10243e8885b084610845c4831303d20d0c0328eb50f661ca42b58583020901960bd81c70229015e20483430f8208b43e187b5107221843e891971d6a04645c48423084208e40f48313018e033440585550aae16b2024c40906863a743e187d108420c3c5a7800b81264382000c66f0cd61994000800b00fa040c02b400b812a016c45d804880030d0c33586770dc61024032806b0002002c0618ff717761f0c12087d10f0a0c6421040658cd610241a186750cee1b8c03285ef1d39019611687c310c21f44388842300f61082002c13d0009013e0948004808f0e4c00240419e86001201fc28b000900f6071800480770a4c0024039850e001201ac291000900c61418004805b0104002400d89b20032013c14302762eba011c143026a31aa010c0f30009003601d80ae800b03dc002802104ee47bc010800504ee008c07e8705001a0a6c45380271f8a0e742e592830595009e01080ad10820e9a011c12b0041003600c800c803b02242408994801b001407b8021001e08340898064800b03dc00c8021017a008c00680050bae0084056800f029a009c0328039014200740168031014a08348a5803e804700142eb8021001e008c280910500c9008e01080050bae003c04f8064800b008c01a801900460254010820102a603f438186811c6e04d40a1811b188e00340028e2e806b00840568803089a0d4420540238032008c43b8021001e0192011c021001e008c4ac80648047008c01080ad001e0534013803900ca0074016803101a6036c06e820d1216452c89a803500fd00e6010800f00aa028403240278042003c5ed806480470084007894900320192010c0f70041002600a8008804305d400c8021004604843818806804703dc0108027049e025402780470072008c150803c80730084013824f012a09f425680450539008e01c800d0046026409f4047809e0084013824f012a035c06c83d9095a011c059404f804e023c0104027804202440278069246617a417d80f7004e1f92034c65f0041013e1338020807b011c1ec402784fe035c2f6402181ee009c4d180f7004e006401080a31349009e07b801900d2008401380ed01e212b4037803d0ace066404e403d801a006407b80ed095a00f409b804f00ee04040408e7b023e388a040ce0701d61c2c6234077803212b407b8093021a0884366833b0ad211a42f68039027d01be07b806f0032038404983c4804f03dc00c802100ee021c04581ef1cde021401380f7003201dc04581ef00d239bc040801100a202dc6498ced1ade07143fb80b4816f03dc03b808b03de008400c817b01d102166b580851b6d022e01080f7003201dc043800d016e047c04540b78032050a045cd6b1c5236dc2b3808582f6347a03bc019214a159c46a8077023e003203bc019214a159c46a8021195a022a034c01900d1011e0878076804f046c6da402181ee0064034800f024a011c0138085016e008403c408580320212013c01900d2011c0138085816e2a52013c01900d2011c01380b71345009e00c8069008e003c0928027002202140b180bb1add021605b8b1a804f1b9c1a1813301020214060816302f602240138409046a0bc412d87e4818335ac01781430019011e007812502622a6c02389a91642051c1a18a9302c62d7c3fa89f10b4603020a9c069029f08c433585f4829739bc11e4147808e102454d413f9c5217b461f40f181e200d205dc5a500d102be05d8c59026a390a009c013015d049e0098154800b049c002413d8026069209cc013044902460488004826f004c87f413184ae0012038c01300e104be00990d081c3004c070412d834e0012080c0130201048688c8004822709cc002410d9d860012085c0130cf1041e00981be820709a400240fd8f8a001207dc2a3000903d6009910881e3004c86940ed80262892073c0132111038e37e8004815b1bc400240a78dde0012049c717000902260098ac080fb004c56b407980262b2a03bc013067d01be009821080bb004c4c4405b80262b8202bc013142d01260098a18808f004c56840418dfe0012010c6e70125000e0108d2b0082133c0014041800a004c0108d2b001a0f0c1ea8bb30032044c694808512be063c6978a2500ae026a010c48d00820064010404180823464006828b0522000c68b8d1505d2) (ReplayFast.packedGroup 5 0x34072801101de21740138148802300ac00780f700063e3c02985670016003407780be8017000c00c800f005603dc0b38e851f7603bc0a44003803203dc2b3800b08be000407b8019001e00ac00180b90ace002c3839129000a03940938001014e00ac07b856700161c1c89480050032003c00180b901ca042c00980610476007400483f70096059c09681f501ea16dc0a485a50051000e2b3800b0e0e0fdc00c80f70056036492c827900061494285400b805a0004053800900160d6409185cb1cd643da005c02d0e12006400780f70056033c2b380050082056c0298059001602e400680e500220a841ba90430caa01c415b808c802300b43848001014e002441386a90ca202a487b400b8056000407b8019001e056c029816700063edc29580a90042039a001c019001e00ac07b81670ace00347428fbb002a008a000c0f700320004005803b0005002e00482cc800700640158003001604e2001c001003200d40288003095a001400b8d9b1b62371c65a803f0021005e0008019006a014400184ad000a050c6588d991b5e1a9401f82891b3d00466d182e90432010c5d0400b8106028c08380950215000e00c80010012036407b8016800300b40008019007a000c10d8e051d0a19c48558359002a0b947a04003803203dc00080050006003406485670022007c04d80bb00160074023804f25060972001c019000600b417280f7000a006c2b380e50272020c083401b801200bc2b4400381ee006401683c50006003c07b80668007001400d8003005e0322001c02d078a025400c8002803700b41e280950032001407280038272028c08540018032006c0a4927d00aa03440628005005a003c0128001000613dc07280f700820964013d0430f1e051403883df06ea0232001c00910e9000600d814924fa0314002800d019203dc2b3801d0272044427e8001000631840398cde800303dc00d814924fa001406480c501ea0154941800d0ace002c4ba8139000200740888025001e009c0e2805f028a13f42504025803603fc0a4401b818a00142db8533017e14dc00c80c901ee007407a813902220004728813b18c900160158004801300b400482e50009002601686cd0aca006400780f7012e158c00880250056002400d862501ca042c093801d0146209c05d813900e20544018802904760492004c02b004a025c00880190aba158c0068e851e820022012c019007603dc02880250aca003c2ad85630daa1fdc03a803702120084073870709f20d240c881f5029500de07b801900a215943fb80750ac61b54010860301cd00ae01682e4805337ac60481411bdd008e74289390291)) (q (ReplayFast.packedGroup 3 0x240018569014e03dc00b800f00560e240b7853d00661dbc36b85cb002200140058015004205d41b3815704de08dc358803f0bd63c343c592b904c1005e009800110fe0034005802b01ee00640028127019100560098009000615a4000887f01ee0064006800b000a03642f680110191004e00480030ad20004053887f005a410c0b780f70032003c0158389001a063c06e80d9008a1dbc2f682ef0099004601580f70032049a006c00b001a000400c812d005603dc007838901bd003600580030056002401690430ad2196c7fa81168017006c001c02b005a03dc00c800f000a00242b380031f1e096402992230016) (q (ReplayFast.packedGroup 2 0x410c031800d00160014008800f000e36640a18d9a801f0034000887f0032005c01d80110026002c0028db1028636ba003c00d000221fc00480030ad2029c016904301ee006400b8051001e00ac1c4816f0a7a00cc3b786d70b9617b406b82b70022001400a87490f2e2ee40038ca8802b004c006800110fe) (ReplayFast.packedGroup 0 0x1ee006400b820d005a000405380190012000c2b4801310fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31672 : (runProg 6 (evenMask 217) (s31672,get4 s31672 0) p31672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h52 h64 h79 h84 h93 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u48 48),Z5052,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u126 Z1544 126),Z6797,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2658,Z7613,Z2658,Z2658⟩⟩,⟨⟨(R Z164 u20 20),Z4044,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z5447 u48 48) u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u106 Z1753 106),Z6894,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2851⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5693,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1962 102),Z7061,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z557,(R (R Z4792 u48 48) u112 112),Z557,Z557⟩,⟨(R Z1362 u28 28),(R Z5871 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,(R Z7297 u28 28),Z2295,Z2295⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5256,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6819 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2680 52),Z7717,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4207,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z5495,Z1023,Z1023⟩,⟨Z1794,Z6925,Z1794,Z1794⟩,(R u52 Z2885 52)⟩,⟨⟨(R u65 Z418 65),Z4640,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1210,Z1210⟩,⟨(R u7 Z1996 7),(R Z7132 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3318⟩,⟨⟨(R u108 Z588 108),Z4880,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1385,Z6728,Z1385,Z1385⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),Z7417,(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z5311 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1655,(R Z6842 u28 28),Z1655,Z1655⟩,⟨Z2758,Z7797,Z2758,Z2758⟩⟩,⟨⟨Z294,Z4296,Z294,Z294⟩,⟨Z1088,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1088,Z1088⟩,⟨Z1831,Z6965,Z1831,Z1831⟩,(R u57 Z2939 57)⟩,⟨⟨(R u106 Z470 106),(R (R (R Z4670 u48 48) u112 112) u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1235,Z5823,Z1235,Z1235⟩,⟨(R Z2055 u48 48),Z7195,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3357⟩,⟨⟨Z654,(R (R Z4930 u48 48) u112 112),Z654,Z654⟩,⟨(R u84 Z1428 84),Z6755,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2524 57),Z7461,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,Z5394,Z935,Z935⟩,⟨(R u65 Z1701 65),Z6864,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z329 71),(R Z4367 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,Z5647,Z1127,Z1127⟩,⟨(R Z1895 u38 38),Z7021,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u57 Z3022 57)⟩,⟨⟨Z500,Z4704,Z500,Z500⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5849 u48 48) u112 112) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),Z7227,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩,⟨⟨(R Z704 u110 110),(R Z5023 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u93 Z1484 93),Z6776,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7521,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,Z5200,Z798,Z798⟩,⟨Z1560,Z6803,Z1560,Z1560⟩,⟨(R Z2662 u116 116),Z7634,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u84 Z181 84),Z4072,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1757 102),Z6900,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2857⟩,⟨⟨(R u71 Z367 71),(R Z4599 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5699,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7072 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z573,Z4835,Z573,Z573⟩,⟨(R Z1366 u28 28),Z6715,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2304 46),(R Z7355 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5285 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,Z6824,Z1634,Z1634⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z7741 u28 28),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z261,Z4239,Z261,Z261⟩,⟨(R u93 Z1051 93),Z5501,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1814,Z6934,Z1814,Z1814⟩,Z2907⟩,⟨⟨(R u65 Z427 65),(R (R Z4651 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R Z5805 u107 107),Z1217,Z1217⟩,⟨(R u71 Z2012 71),Z7147,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3323⟩,⟨⟨Z599,(R (R Z4886 u48 48) u112 112),Z599,Z599⟩,⟨Z1389,Z6735,Z1389,Z1389⟩,⟨Z2418,Z7427,Z2418,Z2418⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,Z5340,Z897,Z897⟩,⟨Z1659,Z6848,Z1659,Z1659⟩,⟨(R Z2767 u125 125),Z7809,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4319,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5630,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z1846 108),Z6976,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z477,Z4676,Z477,Z477⟩,⟨(R u121 Z1265 121),(R Z5837 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u102 Z2069 102),Z7201,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3375⟩,⟨⟨(R u46 Z667 46),Z4949,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1432,Z6759,Z1432,Z1432⟩,⟨(R u121 Z2542 121),Z7471,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5400 u48 48) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1712,Z6871,Z1712,Z1712⟩,Z2827⟩,⟨⟨(R u7 Z335 7),Z4447,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5675 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1900 102),Z7040,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z515,(R Z4719 u127 127),Z515,Z515⟩,⟨Z1325,Z5854,Z1325,Z1325⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7249 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3433⟩,⟨⟨(R u7 Z714 7),Z5033,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6782,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7530 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z807 u79 79) u112 112),Z5220,(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨(R Z1579 u29 29),Z6809,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u52 Z2667 52),(R Z7649 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u84 Z187 84),Z4100,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1010 84),Z5485,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1770,Z6906,Z1770,Z1770⟩,(R Z2872 u127 127)⟩,⟨⟨Z386,(R Z4616 u107 107),Z386,Z386⟩,⟨Z1184,(R Z5704 u127 127),Z1184,Z1184⟩,⟨(R u7 Z1981 7),Z7076,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z578,Z4846,Z578,Z578⟩,⟨Z1372,Z6719,Z1372,Z1372⟩,⟨Z2336,Z7372,Z2336,Z2336⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5293 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,Z6831,Z1640,Z1640⟩,⟨Z2731,(R Z7748 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u102 Z286 102),Z4263,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1060 93),Z5506,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1818,Z6939,Z1818,Z1818⟩,Z2920⟩,⟨⟨Z436,(R (R Z4658 u48 48) u112 112),Z436,Z436⟩,⟨Z1222,(R (R Z5815 u107 107) u127 127),Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z7166,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335⟩,⟨⟨(R Z625 u29 29),Z4891,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1393,Z6742,Z1393,Z1393⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z7439,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z5357,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1677 1),Z6853,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2800 126),Z7826,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4343 u48 48) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,(R (R Z5635 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u108 Z1855 108),(R Z6994 u28 28),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u106 Z481 106),Z4686,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5841 u48 48) u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2083,Z7214,Z2083,Z2083⟩,Z3386⟩,⟨⟨Z680,(R (R Z4984 u48 48) u112 112),Z680,Z680⟩,⟨(R u84 Z1437 84),Z6766,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2550 121),(R Z7502 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4022 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z5407 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1741,Z6886,Z1741,Z1741⟩,Z2839⟩,⟨⟨(R u7 Z339 7),Z4484,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5682,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1911,Z7047,Z1911,Z1911⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4732 u127 127),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R Z1337 u122 122),Z5860,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2212 u44 44),Z7257,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3445⟩,⟨⟨(R u7 Z722 7),(R (R Z5039 u48 48) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6786,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u52 Z2623 52),Z7581,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5244,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1590 93),Z6813,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u52 Z2672 52),(R Z7692 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5490 u48 48) u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1788,Z6920,Z1788,Z1788⟩,(R Z2876 u127 127)⟩,⟨⟨(R u1 Z396 1),(R (R Z4624 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1205 u20 20),(R Z5790 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),Z7123,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z583,(R (R Z4876 u48 48) u112 112),Z583,Z583⟩,⟨Z1376,Z6723,Z1376,Z1376⟩,⟨(R (R Z2345 u110 110) u125 125),Z7404,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z881,(R (R (R Z5297 u48 48) u112 112) u127 127),Z881,Z881⟩,⟨Z1651,Z6838,Z1651,Z1651⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7754 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4267,Z290,Z290⟩,⟨Z1076,(R (R Z5591 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u52 Z1824 52),Z6950,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R Z2927 u116 116)⟩,⟨⟨Z452,(R (R Z4664 u48 48) u112 112),Z452,Z452⟩,⟨(R u84 Z1226 84),(R (R Z5819 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2024,Z7188,Z2024,Z2024⟩,Z3351⟩,⟨⟨(R u93 Z644 93),Z4899,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1424,Z6749,Z1424,Z1424⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z7448 u28 28),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,(R (R (R Z5383 u48 48) u107 107) u112 112),Z915,Z915⟩,⟨(R u65 Z1694 65),Z6858,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z322 71),Z4352,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,Z5641,Z1123,Z1123⟩,⟨(R Z1867 u116 116),Z7003,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3018⟩,⟨⟨(R u106 Z486 106),(R Z4692 u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5845 u48 48) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7219,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3413⟩,⟨⟨(R Z700 u110 110),Z4997,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u93 Z1475 93),Z6771,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u52 Z2564 52),(R Z7512 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3632⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,⟨Z954,Z5431,Z954,Z954⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6890,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,Z2847⟩,⟨⟨(R u7 Z343 7),Z4496,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z5689 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1953 102),Z7056,(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z546,Z4748,Z546,Z546⟩,⟨Z1341,Z5866,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2283 106) 108),Z7273,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3454⟩,⟨⟨Z769,Z5044,Z769,Z769⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6792,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2652,(R Z7596 u28 28),Z2652,Z2652⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u48 48),Z5054,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u126 Z1545 126),Z6798,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2659,Z7615,Z2659,Z2659⟩⟩,⟨⟨(R Z165 u20 20),(R Z4048 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z998 84),Z5448,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1754,Z6895,Z1754,Z1754⟩,Z2852⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5695,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1963 102),Z7062,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4805,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1363 u28 28),(R Z5872 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2296 46),Z7298,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5257 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6820,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2683 52),(R Z7733 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u29 29),Z5496,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1797,Z6926,Z1797,Z1797⟩,Z2888⟩,⟨⟨(R u65 Z421 65),Z4644,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1212,Z1212⟩,⟨(R u7 Z1997 7),(R Z7134 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3319⟩,⟨⟨(R u108 Z590 108),(R (R Z4883 u48 48) u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1386,Z6731,Z1386,Z1386⟩,⟨Z2401,Z7418,Z2401,Z2401⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5315,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1656,(R Z6843 u28 28),Z1656,Z1656⟩,⟨Z2761,Z7798,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z303 7),Z4303,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5625 u48 48) u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1834 52),(R Z6972 u28 28),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z2941 57)⟩,⟨⟨Z472,(R (R (R Z4671 u48 48) u112 112) u127 127),Z472,Z472⟩,⟨(R u57 Z1239 57),Z5825,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2057 102),Z7196,(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3359⟩,⟨⟨Z657,Z4931,Z657,Z657⟩,⟨(R u84 Z1429 84),Z6756,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2535 121),Z7467,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3947 u48 48) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R (R Z5397 u48 48) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u71 Z332 71),Z4424,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,Z5648,Z1128,Z1128⟩,⟨Z1897,Z7024,Z1897,Z1897⟩,(R u57 Z3029 57)⟩,⟨⟨Z503,(R Z4708 u127 127),Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5850 u48 48) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z7237,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3427⟩,⟨⟨(R u7 Z707 7),(R (R Z5028 u107 107) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1485 93),Z6779,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7522 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z801,(R (R Z5201 u48 48) u112 112),Z801,Z801⟩,⟨Z1562,Z6805,Z1562,Z1562⟩,⟨(R Z2663 u116 116),Z7636,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4094 u48 48) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1004 84),(R Z5479 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z1758 106),Z6901,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2858⟩,⟨⟨(R u71 Z368 71),(R Z4600 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5700,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z7073,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z3231⟩,⟨⟨Z574,(R (R Z4842 u48 48) u112 112),Z574,Z574⟩,⟨Z1368,Z6716,Z1368,Z1368⟩,⟨Z2310,(R Z7356 u28 28),Z2310,Z2310⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3822,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5286,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z6826,Z1637,Z1637⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7743 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z268,Z4243,Z268,Z268⟩,⟨Z1053,(R Z5502 u127 127),Z1053,Z1053⟩,⟨(R Z1815 u107 107),(R Z6936 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2912⟩,⟨⟨(R u65 Z428 65),(R (R Z4652 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R Z5809 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),Z7153,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3325⟩,⟨⟨(R Z620 u29 29),(R (R Z4887 u48 48) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1390,(R Z6738 u28 28),Z1390,Z1390⟩,⟨Z2420,Z7433,Z2420,Z2420⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R (R Z5345 u48 48) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1663 1),Z6849,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2769 u125 125),Z7820,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4322,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R (R Z5632 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u108 Z1849 108),Z6983,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2955 121)⟩,⟨⟨Z478,Z4679,Z478,Z478⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5838 u48 48) u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u102 Z2072 102),Z7203,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3382⟩,⟨⟨(R u46 Z670 46),Z4954,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1433,Z6761,Z1433,Z1433⟩,⟨(R u121 Z2544 121),Z7474,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R (R Z5401 u48 48) u112 112),Z943,Z943⟩,⟨(R Z1735 u38 38),Z6875,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2830⟩,⟨⟨(R u7 Z336 7),Z4452,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5677 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1902 102),Z7041,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3033 57)⟩,⟨⟨Z519,Z4723,Z519,Z519⟩,⟨Z1326,Z5855,Z1326,Z1326⟩,⟨Z2202,(R Z7250 u28 28),Z2202,Z2202⟩,Z3437⟩,⟨⟨(R u7 Z716 7),(R (R Z5036 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6783 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2613,Z7543,Z2613,Z2613⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z808 u79 79) u112 112),Z5235,(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R u93 Z1580 93),Z6810,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u52 Z2668 52),Z7668,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z189,Z4111,Z189,Z189⟩,⟨(R u84 Z1013 84),Z5486,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1773,(R Z6907 u28 28),Z1773,Z1773⟩,(R Z2873 u127 127)⟩,⟨⟨Z387,(R (R Z4619 u107 107) u127 127),Z387,Z387⟩,⟨Z1196,Z5705,Z1196,Z1196⟩,⟨(R u7 Z1984 7),Z7077,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u108 Z579 108),Z4847,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1373,Z6720,Z1373,Z1373⟩,⟨Z2339,Z7378,Z2339,Z2339⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z5294 u48 48) u112 112),Z859,Z859⟩,⟨Z1642,Z6832,Z1642,Z1642⟩,⟨Z2735,(R Z7749 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z287,Z4264,Z287,Z287⟩,⟨(R u93 Z1064 93),(R Z5507 u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1819,Z6940,Z1819,Z1819⟩,Z2924⟩,⟨⟨Z440,(R (R Z4659 u48 48) u112 112),Z440,Z440⟩,⟨Z1223,(R (R Z5816 u107 107) u127 127),Z1223,Z1223⟩,⟨(R u71 Z2021 71),Z7173,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3337⟩,⟨⟨(R u93 Z631 93),Z4892,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1421,Z6743,Z1421,Z1421⟩,⟨(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R Z7444 u28 28),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z5358,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1678 1),Z6855,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2803 126),Z7831,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4347,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,(R (R Z5636 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1857,(R Z6995 u28 28),Z1857,Z1857⟩,(R u121 Z2962 121)⟩,⟨⟨(R u106 Z482 106),Z4687,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u121 Z1276 121),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z7216,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3388⟩,⟨⟨Z683,Z4985,Z683,Z683⟩,⟨(R u84 Z1438 84),Z6767,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2551 121),Z7503,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4023 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),Z5409,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6887,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,Z2840⟩,⟨⟨(R u7 Z340 7),(R (R Z4486 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5684,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1914,Z7048,Z1914,Z1914⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z543 u107 107),Z4739,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1338 u122 122),(R Z5861 u127 127),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2213 u44 44),Z7262,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3446⟩,⟨⟨(R u7 Z723 7),(R (R Z5040 u48 48) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6787,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2626,Z7587,Z2626,Z2626⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5250,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6815,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u52 Z2674 52),(R Z7696 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4195,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5491 u48 48) u112 112),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1790,(R Z6922 u28 28),Z1790,Z1790⟩,(R Z2877 u127 127)⟩,⟨⟨(R u1 Z398 1),Z4628,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1992 7),(R Z7128 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3305 126)⟩,⟨⟨Z584,Z4877,Z584,Z584⟩,⟨Z1378,Z6724,Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z7406,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z882,Z5301,Z882,Z882⟩,⟨Z1652,(R Z6839 u28 28),Z1652,Z1652⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7760 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4286 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1077,Z5594,Z1077,Z1077⟩,⟨Z1825,Z6952,Z1825,Z1825⟩,Z2928⟩,⟨⟨Z461,(R (R Z4666 u48 48) u112 112),Z461,Z461⟩,⟨(R u84 Z1227 84),(R (R Z5820 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2030,Z7189,Z2030,Z2030⟩,Z3352⟩,⟨⟨(R Z647 u79 79),Z4901,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u84 Z1425 84),Z6751,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2512 57),(R Z7450 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5390 u48 48) u112 112),Z917,Z917⟩,⟨(R u65 Z1695 65),Z6860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u71 Z325 71),Z4355,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,(R Z5642 u127 127),Z1124,Z1124⟩,⟨Z1871,Z7009,Z1871,Z1871⟩,(R u57 Z3019 57)⟩,⟨⟨Z487,Z4696,Z487,Z487⟩,⟨Z1288,(R (R (R Z5846 u48 48) u112 112) u127 127),Z1288,Z1288⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7220,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3415⟩,⟨⟨(R Z701 u110 110),Z4999,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u93 Z1476 93),Z6772,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u52 Z2576 52),Z7513,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3633⟩⟩,⟨⟨⟨Z156,Z4032,Z156,Z156⟩,⟨Z958,Z5435,Z958,Z958⟩,⟨(R u102 Z1750 102),(R Z6891 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2848⟩,⟨⟨(R u7 Z344 7),Z4498,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5690 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1954 102),(R Z7058 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3104⟩,⟨⟨Z547,Z4776,Z547,Z547⟩,⟨Z1353,(R Z5867 u127 127),Z1353,Z1353⟩,⟨(R u108 (R u106 Z2284 106) 108),Z7275,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3469⟩,⟨⟨Z770,(R Z5046 u127 127),Z770,Z770⟩,⟨(R u126 Z1539 126),Z6794,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2655,Z7598,Z2655,Z2655⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,(R Z5055 u127 127),Z795,Z795⟩,⟨(R u126 Z1546 126),Z6799,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2660 u116 116),Z7622,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z166 u20 20),Z4060,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z999 84),Z5449,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6896,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2854⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5696,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z7069,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4806 u48 48) u112 112),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1364 u28 28),Z6713,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2297 46),Z7299,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3808,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6822,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z7736 u28 28),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4227 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z5497,Z1046,Z1046⟩,⟨Z1803,Z6929,Z1803,Z1803⟩,(R u52 Z2897 52)⟩,⟨⟨(R u65 Z422 65),(R (R Z4649 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R (R (R (R Z5801 u48 48) u107 107) u112 112) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2007 71),Z7140,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3321⟩,⟨⟨(R u108 Z591 108),(R (R Z4884 u48 48) u112 112),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1387,Z6732,Z1387,Z1387⟩,⟨Z2413,Z7420,Z2413,Z2413⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R (R Z5320 u48 48) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1657,(R Z6845 u28 28),Z1657,Z1657⟩,⟨Z2764,Z7802,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),Z4306,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5626,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u52 Z1837 52),Z6973,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u106 Z473 106),(R (R (R Z4672 u48 48) u112 112) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u57 Z1244 57),Z5835,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u102 Z2059 102),Z7197,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3372⟩,⟨⟨Z663,Z4934,Z663,Z663⟩,⟨Z1430,Z6757,Z1430,Z1430⟩,⟨(R u121 Z2538 121),Z7468,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3579⟩⟩,⟨⟨⟨Z87,Z3976,Z87,Z87⟩,⟨(R Z940 u20 20),(R (R Z5398 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1704 65),Z6868,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4442 u48 48) u112 112),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨(R u102 Z1898 102),Z7026,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u57 Z3030 57)⟩,⟨⟨Z512,Z4711,Z512,Z512⟩,⟨Z1316,(R (R (R Z5851 u48 48) u112 112) u127 127),Z1316,Z1316⟩,⟨(R u108 (R u106 Z2166 106) 108),Z7240,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3428⟩,⟨⟨(R u7 Z710 7),(R (R Z5029 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1487 93),Z6780,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7524 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z805 u79 79),(R (R Z5215 u48 48) u112 112),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1563,Z6806,Z1563,Z1563⟩,⟨(R Z2664 u116 116),Z7642,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4095 u48 48) u112 112),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1007 84),(R (R Z5481 u48 48) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1765,Z6903,Z1765,Z1765⟩,Z2863⟩,⟨⟨(R u71 Z369 71),(R Z4604 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5701 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z7074,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u108 Z576 108),Z4843,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1369,Z6717,Z1369,Z1369⟩,⟨(R Z2321 u61 61),(R Z7357 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z5289,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,Z6828,Z1638,Z1638⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7745 u28 28),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R Z269 u38 38),Z4246,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1054 93),Z5503,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1816 u107 107),Z6937,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2913⟩,⟨⟨(R u65 Z430 65),(R (R Z4654 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R Z5812 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),Z7155,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨Z621,(R (R (R Z4888 u48 48) u112 112) u127 127),Z621,Z621⟩,⟨Z1391,Z6740,Z1391,Z1391⟩,⟨(R Z2423 u48 48),Z7436,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z5349,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1666 1),Z6850,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2770 u125 125),Z7822,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R (R Z5633 u48 48) u112 112),Z1105,Z1105⟩,⟨Z1851,Z6985,Z1851,Z1851⟩,(R u121 Z2956 121)⟩,⟨⟨(R u106 Z479 106),Z4683,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1270 121),(R (R Z5839 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2075,Z7204,Z2075,Z2075⟩,Z3384⟩,⟨⟨(R Z673 u30 30),(R (R Z4959 u48 48) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1434 84),Z6764,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4004,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R (R (R Z5402 u48 48) u112 112) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 Z1739 102),Z6884,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2834⟩,⟨⟨(R u7 Z337 7),Z4464,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5679 u107 107) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1903 102),(R Z7043 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 Z3034 57)⟩,⟨⟨Z522,Z4724,Z522,Z522⟩,⟨Z1328,(R Z5856 u127 127),Z1328,Z1328⟩,⟨Z2207,(R Z7252 u28 28),Z2207,Z2207⟩,Z3441⟩,⟨⟨(R u7 Z719 7),(R (R Z5037 u48 48) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6784,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u52 Z2619 52),Z7547,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z809 u79 79) u112 112),(R (R Z5240 u48 48) u112 112),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R u93 Z1581 93),Z6811,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u52 Z2669 52),Z7672,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z194,Z4116,Z194,Z194⟩,⟨(R u84 Z1017 84),(R (R Z5488 u48 48) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1779,Z6910,Z1779,Z1779⟩,Z2874⟩,⟨⟨(R u1 Z389 1),(R (R Z4622 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,(R Z5706 u127 127),Z1197,Z1197⟩,⟨(R u7 Z1986 7),Z7090,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u108 Z581 108),(R (R (R Z4869 u48 48) u107 107) u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1374,(R Z6721 u28 28),Z1374,Z1374⟩,⟨(R (R Z2342 u110 110) u125 125),Z7400,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z5295 u48 48) u112 112),Z864,Z864⟩,⟨Z1644,Z6833,Z1644,Z1644⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7751 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z288 102),Z4265,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1067 93),(R Z5508 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u52 Z1821 52),Z6941,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2925 u116 116)⟩,⟨⟨Z443,(R (R Z4662 u48 48) u112 112),Z443,Z443⟩,⟨Z1224,(R (R Z5817 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u71 Z2022 71),Z7179,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3339⟩,⟨⟨Z632,Z4895,Z632,Z632⟩,⟨(R u84 Z1422 84),Z6745,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R Z7445 u28 28),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z5360,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1689 65),Z6856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 Z319 71),Z4348,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R (R (R Z5637 u48 48) u112 112) u127 127),Z1119,Z1119⟩,⟨(R u108 Z1859 108),(R Z6996 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u106 Z484 106),Z4688,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u121 Z1277 121),(R (R Z5843 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),(R Z7217 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3390⟩,⟨⟨Z689,Z4988,Z689,Z689⟩,⟨(R u84 Z1440 84),(R Z6769 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2556,Z7505,Z2556,Z2556⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4026,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z5410,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1744 102),Z6888,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2842⟩,⟨⟨(R u7 Z341 7),(R (R Z4488 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R Z5687 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,Z7053,Z1923,Z1923⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R Z4744 u48 48) u112 112),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R Z1339 u122 122),(R Z5862 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2214 u44 44),Z7265,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3449⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6788,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2632,(R Z7590 u28 28),Z2632,Z2632⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),(R (R Z5251 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1606,Z6817,Z1606,Z1606⟩,⟨(R u52 Z2677 52),Z7698,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4196,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5492 u48 48) u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1791,Z6923,Z1791,Z1791⟩,Z2878⟩,⟨⟨(R u1 Z402 1),Z4632,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1208 u20 20),(R (R (R Z5797 u48 48) u107 107) u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1993 7),(R Z7129 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z586,Z4878,Z586,Z586⟩,⟨Z1379,Z6725,Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z7410,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,Z5305,Z884,Z884⟩,⟨Z1653,(R Z6840 u28 28),Z1653,Z1653⟩,⟨Z2755,(R Z7767 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4288 u48 48) u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1079,Z5596,Z1079,Z1079⟩,⟨(R u52 Z1828 52),Z6954,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R Z2929 u116 116)⟩,⟨⟨(R Z462 u42 42),(R (R Z4667 u48 48) u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1228,(R (R Z5821 u48 48) u112 112),Z1228,Z1228⟩,⟨Z2036,(R Z7192 u28 28),Z2036,Z2036⟩,Z3353⟩,⟨⟨Z652,(R Z4903 u127 127),Z652,Z652⟩,⟨Z1426,Z6752,Z1426,Z1426⟩,⟨(R u57 Z2516 57),(R Z7452 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z5391,Z928,Z928⟩,⟨(R u65 Z1698 65),Z6862,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z326 71),Z4359,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,Z5644,Z1125,Z1125⟩,⟨(R Z1893 u38 38),Z7016,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3020 57)⟩,⟨⟨Z493,Z4700,Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5847 u48 48) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7222,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3422⟩,⟨⟨(R Z702 u110 110),(R Z5001 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u93 Z1479 93),Z6773,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7515,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3642⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4038,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z961,(R (R Z5436 u48 48) u112 112),Z961,Z961⟩,⟨(R u102 Z1751 102),Z6892,(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2849⟩,⟨⟨(R u71 Z361 71),Z4508,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R (R Z5691 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1957 102),Z7059,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u108 Z3107 108)⟩,⟨⟨Z548,(R (R Z4777 u48 48) u112 112),Z548,Z548⟩,⟨Z1355,(R Z5868 u127 127),Z1355,Z1355⟩,⟨(R u108 Z2288 108),Z7291,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3470⟩,⟨⟨Z775,Z5048,Z775,Z775⟩,⟨(R u126 Z1541 126),Z6795,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2656,Z7605,Z2656,Z2656⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z796,Z5196,Z796,Z796⟩,⟨Z1553,Z6801,Z1553,Z1553⟩,⟨(R Z2661 u116 116),Z7631,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u84 Z179 84),Z4064,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1001 84),Z5451,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6898,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2855⟩,⟨⟨(R u71 Z366 71),(R Z4598 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5698,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z7070,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4831 u48 48) u112 112),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z6714,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2300 46),Z7300,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5282 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,Z6823,Z1633,Z1633⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7738 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z247,Z4236,Z247,Z247⟩,⟨(R Z1049 u29 29),(R Z5498 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1813 u107 107),Z6931,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4650 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R Z5804 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2010 71),Z7145,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3322⟩,⟨⟨(R u108 Z592 108),(R (R Z4885 u48 48) u112 112),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1388,Z6733,Z1388,Z1388⟩,⟨Z2415,Z7422,Z2415,Z2415⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5325,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1658,(R Z6847 u28 28),Z1658,Z1658⟩,⟨(R Z2766 u125 125),Z7803,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4308,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5629,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1845,Z6975,Z1845,Z1845⟩,(R u57 Z2947 57)⟩,⟨⟨(R u106 Z476 106),Z4674,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1245 57),(R Z5836 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u102 Z2068 102),Z7199,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3373⟩,⟨⟨(R u46 Z665 46),(R (R Z4945 u48 48) u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u84 Z1431 84),Z6758,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),Z7469,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,⟨(R Z941 u20 20),(R (R Z5399 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1706,Z6869,Z1706,Z1706⟩,Z2826⟩,⟨⟨Z334,(R (R Z4443 u48 48) u112 112),Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1899 102),Z7037,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z3031 57)⟩,⟨⟨Z514,Z4716,Z514,Z514⟩,⟨Z1322,(R (R (R Z5852 u48 48) u112 112) u127 127),Z1322,Z1322⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7248 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3430⟩,⟨⟨(R u7 Z713 7),Z5031,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1490 93),Z6781,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2611 u122 122),(R Z7528 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z806 u79 79) u112 112),Z5219,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R Z1574 u29 29),(R Z6808 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2665,(R Z7646 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u84 Z186 84),Z4099,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),Z5482,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1767,Z6905,Z1767,Z1767⟩,Z2864⟩,⟨⟨(R u71 Z370 71),(R Z4610 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5702,Z1182,Z1182⟩,⟨Z1977,Z7075,Z1977,Z1977⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z577,Z4844,Z577,Z577⟩,⟨Z1370,Z6718,Z1370,Z1370⟩,⟨Z2332,Z7367,Z2332,Z2332⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5292 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1639,(R Z6829 u28 28),Z1639,Z1639⟩,⟨Z2719,(R Z7747 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R Z270 u38 38),Z4248,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1058 93),Z5504,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1817 u107 107),Z6938,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2914⟩,⟨⟨(R u65 Z431 65),(R (R Z4655 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),(R Z5814 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2018 71),Z7164,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3333⟩,⟨⟨(R Z623 u29 29),Z4889,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1392,Z6741,Z1392,Z1392⟩,⟨(R Z2425 u48 48),Z7437,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R (R Z5356 u48 48) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),Z6851,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2771 u125 125),Z7824,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4342 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R (R Z5634 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u108 Z1853 108),Z6991,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2957 121)⟩,⟨⟨Z480,Z4684,Z480,Z480⟩,⟨(R u121 Z1271 121),(R (R Z5840 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2081 u112 112),Z7206,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3385⟩,⟨⟨Z679,Z4963,Z679,Z679⟩,⟨(R u84 Z1435 84),Z6765,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),Z7501,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4014 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z5403,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1740 106),Z6885,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2836⟩,⟨⟨(R u7 Z338 7),(R Z4478 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z5680 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1905 102),Z7046,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z540 u79 79),(R Z4727 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1336 u122 122),Z5858,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2210 u44 44),(R Z7254 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3443⟩,⟨⟨(R u7 Z720 7),(R (R Z5038 u48 48) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6785,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u52 Z2620 52),Z7549,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5241,Z811,Z811⟩,⟨Z1584,Z6812,Z1584,Z1584⟩,⟨(R u52 Z2671 52),Z7677,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4120 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5489 u48 48) u112 112),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1787,Z6916,Z1787,Z1787⟩,(R Z2875 u127 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z4623 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),Z7102,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u108 Z582 108),(R (R Z4875 u107 107) u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1375,Z6722,Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7401 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R (R Z5296 u48 48) u112 112),Z869,Z869⟩,⟨Z1649,Z6834,Z1649,Z1649⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7753 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u102 Z289 102),Z4266,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1072,Z5590,Z1072,Z1072⟩,⟨Z1822,(R Z6949 u28 28),Z1822,Z1822⟩,(R Z2926 u116 116)⟩,⟨⟨Z446,(R (R Z4663 u48 48) u112 112),Z446,Z446⟩,⟨(R u84 Z1225 84),(R (R Z5818 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2023 71),Z7185,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341⟩,⟨⟨(R u93 Z635 93),Z4896,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1423,Z6748,Z1423,Z1423⟩,⟨(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),(R Z7446 u28 28),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R Z5362 u127 127),Z909,Z909⟩,⟨(R u65 Z1692 65),Z6857,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1121,Z5640,Z1121,Z1121⟩,⟨(R u108 Z1862 108),(R Z6998 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u106 Z485 106),(R Z4691 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5844 u48 48) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2100 57),Z7218,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3412⟩,⟨⟨Z692,(R (R Z4995 u48 48) u112 112),Z692,Z692⟩,⟨Z1443,Z6770,Z1443,Z1443⟩,⟨Z2560,Z7507,Z2560,Z2560⟩,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4028,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z5415,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1746 106),Z6889,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2843⟩,⟨⟨(R u7 Z342 7),Z4492,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5688 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1951 102),Z7055,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3071⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4745,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R Z1340 u122 122),Z5864,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z7271,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3452⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6790,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2651,(R Z7594 u28 28),Z2651,Z2651⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5253,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z6818,Z1614,Z1614⟩,⟨(R u52 Z2678 52),Z7713,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4203,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5493 u48 48) u112 112) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1792,Z6924,Z1792,Z1792⟩,(R u52 Z2884 52)⟩,⟨⟨(R u65 Z415 65),Z4636,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),(R Z7130 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3317⟩,⟨⟨(R u108 Z587 108),Z4879,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1384,Z6726,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7416,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5310,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1654,(R Z6841 u28 28),Z1654,Z1654⟩,⟨Z2757,Z7777,Z2757,Z2757⟩⟩,⟨⟨(R u102 Z293 102),Z4291,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1082,(R Z5597 u127 127),Z1082,Z1082⟩,⟨(R u52 Z1830 52),Z6964,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R Z2930 u116 116)⟩,⟨⟨Z467,(R (R Z4668 u48 48) u112 112),Z467,Z467⟩,⟨Z1232,(R (R (R Z5822 u48 48) u112 112) u127 127),Z1232,Z1232⟩,⟨(R Z2053 u38 38),Z7193,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3355⟩,⟨⟨Z653,Z4925,Z653,Z653⟩,⟨Z1427,(R Z6754 u28 28),Z1427,Z1427⟩,⟨(R u57 Z2518 57),Z7454,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z932,Z5392,Z932,Z932⟩,⟨(R u65 Z1700 65),Z6863,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨(R u71 Z328 71),Z4364,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,Z5645,Z1126,Z1126⟩,⟨(R Z1894 u38 38),Z7017,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u57 Z3021 57)⟩,⟨⟨Z499,Z4702,Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5848 u48 48) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z7224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5022 u48 48) u107 107) u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u93 Z1481 93),Z6774,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2596,Z7517,Z2596,Z2596⟩,Z3644⟩⟩,⟨⟨⟨Z163,Z4042,Z163,Z163⟩,⟨Z969,Z5440,Z969,Z969⟩,⟨(R u106 Z1752 106),Z6893,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2850⟩,⟨⟨(R u71 Z362 71),(R Z4511 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1960 102),Z7060,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u108 Z3116 108)⟩,⟨⟨Z551,Z4781,Z551,Z551⟩,⟨Z1358,Z5869,Z1358,Z1358⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),Z7295,(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,Z3471⟩,⟨⟨Z779,Z5049,Z779,Z779⟩,⟨(R u126 Z1542 126),(R Z6796 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2657,Z7612,Z2657,Z2657⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31672 ok31672)
