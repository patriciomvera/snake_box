import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s26600 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523976) (lf 90117) (lf 90117)) (node (lf 102815948431523) (lf 981884780768084022) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 6125039690877872898070) (lf 13893198023) (lf 13893198023)) (lf 3162383)) (node (node (lf 647199) (lf 105559827677208) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 131948912345160) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070879) (lf 7674755349754201849888) (lf 14967070879) (lf 14967070879)) (lf 3473723)) (node (node (lf 819742003734659206) (lf 1053944574500093980) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184565) (lf 7305604282303086018568) (lf 136902151184565) (lf 136902151184565)) (lf 131407411765419) (lf 3506547)) (node (node (lf 87046201075363972919787536) (lf 963864884700430380) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557171361) (lf 7674566187574735667212) (lf 106115557171361) (lf 106115557171361)) (lf 8121147447) (lf 128651921014812))) (node (node (node (lf 89070240874630) (lf 128649974775819) (lf 89070240874630) (lf 89070240874630)) (node (lf 1351104630041640972) (lf 963872580610621498) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174948559) (lf 7453250300183650320406) (lf 16174948559) (lf 16174948559)) (lf 3408153)) (node (node (lf 1695919) (lf 131948912312344) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 1117012562409160794) (lf 12282405043) (lf 12282405043)) (node (lf 128658297348258) (lf 7674737338654227218470) (lf 128658297348258) (lf 128658297348258)) (lf 3293511)) (node (node (lf 102815008776339) (lf 128649974579228) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 6494019600652427411464) (lf 105015911276699) (lf 105015911276699)) (lf 13503521126143666995246) (lf 9059926040)) (node (node (lf 15235063971) (lf 7896026217641687826484) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 7010555458514021908492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 206716307161192) (lf 837768490630152203))) (node (node (node (lf 1122313) (lf 98959536390168) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 963875879145504832) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 7674566195271317061658) (lf 16577650887) (lf 16577650887)) (lf 3227943)) (node (node (lf 10805715081) (lf 94564711235612) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447589) (lf 9150666050922397696102) (lf 103916265447589) (lf 103916265447589)) (node (lf 127008828350631) (lf 909831590682116158) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)) (node (node (lf 2214830093) (lf 131948912312348) (lf 2214830093) (lf 2214830093)) (node (lf 35738356244511) (lf 675616911396077580) (lf 35738356244511) (lf 35738356244511)) (lf 16040911023) (lf 9060515864)) (node (node (lf 56628540203047) (lf 8855401024664405458996) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 936831191234035732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 140753999085790) (lf 100064887046198))) (node (node (node (lf 1663115) (lf 94564711235608) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1080969471202164800) (lf 12819226795) (lf 12819226795)) (node (lf 122060489179290) (lf 7305676353091263610912) (lf 122060489179290) (lf 122060489179290)) (lf 3260721)) (node (node (lf 29139004465171) (lf 1116991671687872540) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642841255) (lf 909801896485748744) (lf 105015642841255) (lf 105015642841255)) (lf 66527500755017) (lf 3391851)) (node (node (lf 14966595743) (lf 8043600165833586163756) (lf 14966595743) (lf 14966595743)) (node (lf 12819325103) (lf 6051207673089068548108) (lf 12819325103) (lf 12819325103)) (lf 1085498367919390896) (lf 4832067595)) (node (node (lf 11879637129) (lf 837769591081353270) (lf 11879637129) (lf 11879637129)) (node (lf 129756332376204) (lf 765702099425329172) (lf 129756332376204) (lf 129756332376204)) (lf 3326211) (lf 1116994971498381370)))) (node (node (node (node (lf 155659) (lf 1035945571099918422) (lf 155659) (lf 155659)) (node (lf 129205167022243) (lf 8855419040162426601526) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 7305631311597431685142) (lf 16040714439) (lf 16040714439)) (lf 3293455)) (node (node (lf 1187975) (lf 1116998268757737496) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 1117024657037197384) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510338081) (lf 999887085186564128) (lf 6510338081) (lf 6510338081)) (lf 3326271)) (node (node (lf 7896026205551422750854) (lf 981890277923356700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 828750301493461000) (lf 1531963) (lf 1531963)) (lf 1071986469458493610) (lf 3408249)) (node (node (lf 105563922088080) (lf 981879283209945132) (lf 105563922088080) (lf 105563922088080)) (node (lf 7121298999747529801888) (lf 7305649320498383061004) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2040055) (lf 136348502523932))) (node (node (node (lf 1409392645) (lf 136347495694347) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059301) (lf 1080966172667084858) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839151171) (lf 7305766419586253045782) (lf 5839151171) (lf 5839151171)) (lf 3195163)) (node (node (lf 2214731789) (lf 131948912345112) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 126450683117664) (lf 12550856883) (lf 12550856883)) (node (lf 195719848542244) (lf 7305703380186586021930) (lf 195719848542244) (lf 195719848542244)) (lf 3162443)) (node (node (lf 837756402512576650) (lf 117654187327516) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855787295844155546) (lf 792708308187611144) (lf 855787295844155546) (lf 855787295844155546)) (lf 13503516619794991923246) (lf 100064618266648)) (node (node (lf 12013887651) (lf 837768491569725492) (lf 12013887651) (lf 12013887651)) (node (lf 117661570228358) (lf 909828289194442764) (lf 117661570228358) (lf 117661570228358)) (lf 2105581) (lf 981883683873701940))) (node (node (node (lf 9740205138888510980100) (lf 4832067608) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1035933474257174592) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 7674737332057157451802) (lf 122609976533143) (lf 122609976533143)) (lf 3162411)) (node (node (lf 14027071633) (lf 1116987273641295900) (lf 14027071633) (lf 14027071633)) (node (lf 103366241173668) (lf 5903588682303826657288) (lf 103366241173668) (lf 103366241173668)) (node (lf 135805189808295) (lf 7453376422963449479230) (lf 135805189808295) (lf 135805189808295)) (lf 3342687)) (node (node (lf 2214846487) (lf 131948912345116) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 747674506507747340) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 62129856913457) (lf 136348502523928)) (node (node (lf 10847144912193109417990) (lf 9150566944242804670516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698537163) (lf 101165404733460) (lf 14698537163) (lf 14698537163)) (lf 135255903944894) (lf 1080963975456096310))) (node (node (node (lf 9887652997286160605194) (lf 98962489376792) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16040583343) (lf 1116998268758032448) (lf 16040583343) (lf 16040583343)) (node (lf 745501) (lf 7674638256163890004000) (lf 745501) (lf 745501)) (lf 3391797)) (node (node (lf 1237015) (lf 981884780365135900) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 5682272789415183171592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66528037642313) (lf 3162479)) (node (node (lf 12819095703) (lf 837764093523214380) (lf 12819095703) (lf 12819095703)) (node (lf 7084410014100092207262) (lf 7305586270103599759372) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 974947) (lf 119852807454731)) (node (node (lf 12416589961) (lf 864791188845625398) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 792726996127137812) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 105562176782400)))) (node (node (node (node (lf 548883) (lf 119853479051275) (lf 548883) (lf 548883)) (node (lf 8633913991695749628042) (lf 1080963973644025910) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 8781370837496880168982) (lf 53331750412361) (lf 53331750412361)) (lf 3227925)) (node (node (lf 1302667) (lf 117654187327512) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 117654455844950) (lf 16174686353) (lf 16174686353)) (node (lf 1859683) (lf 7453250307880231714852) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 18143619751945) (lf 1053947873035026460) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414164371814629402) (lf 7674566185375712411656) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1941739) (lf 3506553)) (node (node (lf 2617548835) (lf 94564711661612) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 7305658327697637818380) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023655) (lf 837764097751072812))) (node (node (node (lf 73735) (lf 131948912345099) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 981886979791339578) (lf 103915460010125) (lf 103915460010125)) (node (lf 47834326425623) (lf 891795196571336726) (lf 47834326425623) (lf 47834326425623)) (lf 3326235)) (node (node (lf 5435957257) (lf 1117021358502264856) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 1117019159478976608) (lf 12550824083) (lf 12550824083)) (node (lf 61029942616103) (lf 891806191687614506) (lf 61029942616103) (lf 61029942616103)) (lf 3293515)) (node (node (lf 8043618172539877081226) (lf 119853479051292) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 7305766411889671651336) (lf 12685107381) (lf 12685107381)) (lf 132507192058031) (lf 9060286488)) (node (node (lf 55528894275619) (lf 864790089333997620) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874311) (lf 891789699013197836) (lf 57729796874311) (lf 57729796874311)) (lf 17249001695) (lf 1053941277911760948))) (node (node (node (lf 1138699) (lf 6711115800) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 963875879816708160) (lf 4228243495) (lf 4228243495)) (node (lf 2031830) (lf 7674584212968361459744) (lf 2031830) (lf 2031830)) (lf 3309867)) (node (node (lf 1543675923) (lf 98960878764060) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 7305541231908302716936) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108012517094375590) (lf 936853183077679166) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391845)) (node (node (lf 4228112411) (lf 1117021358502264860) (lf 4228112411) (lf 4228112411)) (node (lf 106115691405495) (lf 855760899175251980) (lf 106115691405495) (lf 106115691405495)) (lf 1657386792662138928) (lf 98959536390155)) (node (node (lf 15503581351) (lf 1080962874132398132) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398212746) (lf 765699900402040852) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 17249018097) (lf 102261024309259))) (node (node (node (lf 253969) (lf 1116992771199516696) (lf 253969) (lf 253969)) (node (lf 62126769446929) (lf 117654455763016) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332690001999) (lf 909828290536620064) (lf 53332690001999) (lf 53332690001999)) (lf 3522869)) (node (node (lf 47832446984211) (lf 1053942375476805660) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 6493929528659879837704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 58830516477995) (lf 3342703)) (node (node (lf 35736342732825) (lf 9150422824656682041388) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926223028256) (lf 828747003226963980) (lf 175926223028256) (lf 175926223028256)) (lf 1666396739890462770) (lf 9328918556)) (node (node (lf 101166882275464) (lf 100062269603894) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 108863999754260) (lf 7449731147) (lf 7449731147)) (lf 3227913) (lf 1116998268757737479)))) (node (node (node (node (lf 1335431) (lf 6711672843) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1116992771199893558) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 7305658333195195957270) (lf 62127843385361) (lf 62127843385361)) (lf 3227927)) (node (node (lf 1433735) (lf 1080983764853276696) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 119853479100506) (lf 3691421747) (lf 3691421747)) (node (lf 7181492323) (lf 792723701350400036) (lf 7181492323) (lf 7181492323)) (lf 3162439)) (node (node (lf 50031738740763) (lf 119852807815196) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559963) (lf 6493992579054663139336) (lf 105016045559963) (lf 105016045559963)) (lf 1941677) (lf 3416479)) (node (node (lf 6644097059) (lf 1116987273641721900) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 7305676342096147333132) (lf 1630279) (lf 1630279)) (lf 16577781943) (lf 94564711235595))) (node (node (node (lf 1122439) (lf 1080992562489983082) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 1053944574500405306) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12618104422856248672278) (lf 1071939182069088278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277089)) (node (node (lf 9731940489) (lf 864785690750451740) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856916) (lf 1117019159478976612) (lf 169328347856916) (lf 169328347856916)) (node (lf 108203214782563847118798918) (lf 7674737344151785357360) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293521)) (node (node (lf 15944730714125) (lf 1117012562409111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 8191246156226359771144) (lf 12685058221) (lf 12685058221)) (lf 131407411994831) (lf 6442647559)) (node (node (lf 12148056227) (lf 98962489540660) (lf 12148056227) (lf 12148056227)) (node (lf 1477237857751474246) (lf 747680004065902612) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 16577847519) (lf 100064618414134))) (node (node (node (lf 614411) (lf 136347495137304) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 9150566950839874437184) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 7453232291282698944544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522861)) (node (node (lf 12013723795) (lf 98962757812252) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 747672307484491784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66527500755045) (lf 1071965570348154950) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 6375858207) (lf 810742497637990444) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 999876089398591500) (lf 12953575583) (lf 12953575583)) (lf 132507057660081) (lf 102263641554972)) (node (node (lf 11879637157) (lf 8855473082258443518004) (lf 11879637157) (lf 11879637157)) (node (lf 1941707) (lf 891800691847462932) (lf 1941707) (lf 1941707)) (lf 3195139) (lf 1053944576446644282))) (node (node (node (lf 385035) (lf 1116994970222805016) (lf 385035) (lf 385035)) (node (lf 11216124835161333661712) (lf 128649974775880) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12913148743045081579550) (lf 7453376406470775062560) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522871)) (node (node (lf 84023517546408279848181766) (lf 981886979388424220) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953526455) (lf 7674521149379438624776) (lf 12953526455) (lf 12953526455)) (lf 1630361895557480490) (lf 3482023)) (node (node (lf 53330676293657) (lf 864785693166534700) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 6272613637970259607564) (lf 106115691389105) (lf 106115691389105)) (lf 16510632114) (lf 9328951324)) (node (node (lf 90067113590792198824411146) (lf 963870382258569270) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 111057654333460) (lf 14027448523) (lf 14027448523)) (lf 3178765) (lf 9060483144))))) (node (node (node (node (node (lf 155653) (lf 117656804655190) (lf 155653) (lf 155653)) (node (lf 129204227498147) (lf 981884781036519478) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 6493974572352735019030) (lf 14966972619) (lf 14966972619)) (lf 3211535)) (node (node (lf 647215) (lf 1035933474257109016) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 136347495727176) (lf 12953460909) (lf 12953460909)) (node (lf 14967038159) (lf 909815092638990368) (lf 14967038159) (lf 14967038159)) (lf 3162431)) (node (node (lf 963857191810515078) (lf 1116994970222805020) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16711622837) (lf 6125039683181291503624) (lf 16711622837) (lf 16711622837)) (lf 129207851638955) (lf 3539315)) (node (node (lf 105563922088080) (lf 963864884968865836) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115288670369) (lf 720652913172807692) (lf 106115288670369) (lf 106115288670369)) (lf 7986798679) (lf 128649974218763))) (node (node (node (lf 872488965) (lf 131948912312331) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 102261024423994) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948497) (lf 765694407004733462) (lf 16174948497) (lf 16174948497)) (lf 3424537)) (node (node (lf 7600842271574581133446) (lf 136347495694360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 1117012562409193562) (lf 12550840499) (lf 12550840499)) (node (lf 195720049893474) (lf 891803992664358950) (lf 195720049893474) (lf 195720049893474)) (lf 3342663)) (node (node (lf 120407194820755) (lf 131948912115740) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 7305676339897124077576) (lf 105015911211163) (lf 105015911211163)) (lf 110620845065368920025317422) (lf 1879244811)) (node (node (lf 11476983971) (lf 8043600170231632674868) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 7305703363693911605260) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 25233924214) (lf 98965106786356))) (node (node (node (lf 40133852209157) (lf 100059182235672) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288719403) (lf 981890277923422272) (lf 3288719403) (lf 3288719403)) (node (lf 14430036119) (lf 7453223280784909303834) (lf 14430036119) (lf 14430036119)) (lf 3260711)) (node (node (lf 11879456905) (lf 1035922479140667420) (lf 11879456905) (lf 11879456905)) (node (lf 846777897163571364) (lf 630578715964833800) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 135805726941383) (lf 936857586492899398) (lf 135805726941383) (lf 135805726941383)) (lf 3391835)) (node (node (lf 10477894764999764770828) (lf 136347495694364) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356211759) (lf 693631310173995020) (lf 35738356211759) (lf 35738356211759)) (lf 8855513644349823500462) (lf 126452897726488)) (node (node (lf 10846928735012479320070) (lf 981883681256456244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175328513094792527882) (lf 999881586956746772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 140753999085758) (lf 100062269456395))) (node (node (node (lf 1155085) (lf 1035922479140667416) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1116998268757999680) (lf 16040452267) (lf 16040452267)) (node (lf 14698496154) (lf 7453250305681208459296) (lf 14698496154) (lf 14698496154)) (lf 3309873)) (node (node (lf 29139004497941) (lf 837769590141796380) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 936823494652624904) (lf 105015642742935) (lf 105015642742935)) (lf 66528037642341) (lf 3441003)) (node (node (lf 10671579287) (lf 819749696624312364) (lf 10671579287) (lf 10671579287)) (node (lf 12819325087) (lf 6272568601973985820684) (lf 12819325087) (lf 12819325087)) (lf 9445818464107209818288) (lf 9328721948)) (node (node (lf 12416508041) (lf 8043618185729653817398) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 792723697592205332) (lf 1695823) (lf 1695823)) (lf 3449251) (lf 105562176553024)))) (node (node (node (node (lf 286731) (lf 1080981567373705302) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 100062269800502) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 7674566193072293806102) (lf 16040845519) (lf 16040845519)) (lf 3326223)) (node (node (lf 1302673) (lf 119852807815192) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 981902372954128470) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332689952801) (lf 1071944679627227168) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 18143619768341) (lf 105559559241756) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576115755) (lf 7010483398720960593928) (lf 34638576115755) (lf 34638576115755)) (lf 1062978719843958954) (lf 3424633)) (node (node (lf 105563922088080) (lf 8486484153190006341676) (lf 105563922088080) (lf 105563922088080)) (node (lf 9445602264933595545776) (lf 7453223273088327909388) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16712130791) (lf 136347495137291))) (node (node (node (lf 2483134469) (lf 126452897726564) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 1116994970222919738) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839151123) (lf 855766399552307222) (lf 5839151123) (lf 5839151123)) (lf 3244315)) (node (node (lf 3288473613) (lf 136347495727128) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 128649974808672) (lf 12282388643) (lf 12282388643)) (node (lf 195720049893412) (lf 792726999885283370) (lf 195720049893412) (lf 195720049893412)) (lf 3195211)) (node (node (lf 981871590588432522) (lf 1035945568885194780) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 846779546229620890) (lf 891813890416492552) (lf 846779546229620890) (lf 846779546229620890)) (lf 132507192090855) (lf 102263641554968)) (node (node (lf 15235113123) (lf 8043618184630142189620) (lf 15235113123) (lf 15235113123)) (node (lf 126457663250566) (lf 999900281742016524) (lf 126457663250566) (lf 126457663250566)) (lf 2105533) (lf 98965375418420))) (node (node (node (lf 9740205143286557491204) (lf 117653515763736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468903) (lf 1080969471201968192) (lf 3154468903) (lf 3154468903)) (node (lf 135804116066455) (lf 891797395594592282) (lf 135804116066455) (lf 135804116066455)) (lf 3195179)) (node (node (lf 14027202705) (lf 819754091852234780) (lf 14027202705) (lf 14027202705)) (node (lf 103366442524836) (lf 6051162634893771505672) (lf 103366442524836) (lf 103366442524836)) (node (lf 1108016365720846534) (lf 7674737351848366751806) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3490145)) (node (node (lf 4228128799) (lf 136347495727132) (lf 4228128799) (lf 4228128799)) (node (lf 11732417495893935505438) (lf 765688905285664780) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 62129856716849) (lf 94567060045852)) (node (node (lf 88859811120685952352403462) (lf 98962758172724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772278987) (lf 891797393312530452) (lf 15772278987) (lf 15772278987)) (lf 2105593) (lf 102263641669690))) (node (node (node (lf 11611021453) (lf 963870381587218456) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 8855473088855513284672) (lf 1450033) (lf 1450033)) (node (lf 794653) (lf 792721502327144480) (lf 794653) (lf 794653)) (lf 3424565)) (node (node (lf 30238650343447) (lf 100062001020956) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 5903633718300100444168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1925227) (lf 3260783)) (node (node (lf 14966579351) (lf 8043618180232095678508) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 675616916899020812) (lf 1581121) (lf 1581121)) (lf 974899) (lf 119856096296988)) (node (node (lf 828759099600830600) (lf 8043645207327418089526) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 909820588183601172) (lf 7449747535) (lf 7449747535)) (lf 3383707) (lf 1035933476472012864)))) (node (node (node (node (lf 548899) (lf 119856096378970) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 1116992771199860790) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 6272631657866327261206) (lf 62127843434569) (lf 62127843434569)) (lf 3277077)) (node (node (lf 1433739) (lf 1080981565829988376) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 1035945568885276758) (lf 132504104607889) (lf 132504104607889)) (node (lf 6913040483) (lf 765702103586127908) (lf 6913040483) (lf 6913040483)) (lf 3473729)) (node (node (lf 1261025489527685140) (lf 1080969471201902620) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1414162721943142426) (lf 8191075019440519381000) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15906726061) (lf 3539321)) (node (node (lf 2885984291) (lf 1035922479141093420) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 6494019602851450667020) (lf 5033746499) (lf 5033746499)) (lf 2023639) (lf 837764092583575563))) (node (node (node (lf 188423) (lf 131950724382820) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 8486484160886587736122) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317907527) (lf 8781541974282720559126) (lf 65427317907527) (lf 65427317907527)) (lf 3391773)) (node (node (lf 3288604689) (lf 1117024657037197336) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1117021358502264928) (lf 1482805) (lf 1482805)) (node (lf 57731273252903) (lf 7674755355251759988778) (lf 57731273252903) (lf 57731273252903)) (lf 3342667)) (node (node (lf 18143888236565) (lf 1035947767908483100) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 7674701293364533772296) (lf 12685107373) (lf 12685107373)) (lf 16175194319) (lf 117656804573208)) (node (node (lf 55528894341157) (lf 8043645206227906461748) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 8781541968785162420236) (lf 44535120453641) (lf 44535120453641)) (lf 17248936159) (lf 1080962875676033076))) (node (node (node (lf 106507) (lf 126450682527768) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 981890278326222912) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 738678306798600224) (lf 1794139) (lf 1794139)) (lf 3391789)) (node (node (lf 1812111379) (lf 963869282075574300) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 675614712372822024) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108016365720617126) (lf 909835983359918150) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424613)) (node (node (lf 6375596059) (lf 1117024657037197340) (lf 6375596059) (lf 6375596059)) (node (lf 12953575611) (lf 891789696731086860) (lf 12953575611) (lf 12953575611)) (lf 1657386792259289136) (lf 100064618266652)) (node (node (lf 15503646887) (lf 1116991671688233012) (lf 15503646887) (lf 15503646887)) (node (lf 1712331) (lf 792721498568917012) (lf 1712331) (lf 1712331)) (lf 17249018049) (lf 102263641899066))) (node (node (node (lf 385041) (lf 102259413696536) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 119853210615880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909938767) (lf 101165808025632) (lf 52232909938767) (lf 52232909938767)) (lf 3359031)) (node (node (lf 47832447049751) (lf 1080963973643681820) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 828744803935240200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630363545429098570) (lf 3408241)) (node (node (lf 53328528777241) (lf 864785691287486508) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926222913568) (lf 7305604284502109274124) (lf 175926222913568) (lf 175926222913568)) (lf 2023651) (lf 6711115783)) (node (node (lf 101166882259080) (lf 1080963973643829302) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 12348882964) (lf 6375989319) (lf 6375989319)) (lf 3260681) (lf 117656804573256)))) (node (node (node (node (lf 1204363) (lf 9328951392) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 8855473083357955145782) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 747680008495218710) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277079)) (node (node (lf 1695879) (lf 6711672856) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1035947767908532314) (lf 3959857203) (lf 3959857203)) (node (lf 15772475619) (lf 7674737337554715590692) (lf 15772475619) (lf 15772475619)) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 6443040796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399648923) (lf 738665112659066888) (lf 103916399648923) (lf 103916399648923)) (lf 1957999) (lf 3383707)) (node (node (lf 11208532131) (lf 1035922479141126188) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 7453250294686092181516) (lf 56630687899719) (lf 56630687899719)) (lf 16577650871) (lf 1080958477897957420))) (node (node (node (lf 1237127) (lf 1117021359777448042) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1116994970223116346) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104419007622332438) (lf 6272613645666841002010) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195173)) (node (node (lf 10805715085) (lf 94562832187420) (lf 10805715085) (lf 10805715085)) (node (lf 1387137825643986964) (lf 1080992560946430052) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 108203214782563847118798886) (lf 891809490222497840) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342673)) (node (node (lf 1946378261) (lf 6711672860) (lf 1946378261) (lf 1946378261)) (node (lf 864795044787683500) (lf 891787499989942280) (lf 864795044787683500) (lf 864795044787683500)) (lf 16040943823) (lf 9060483096)) (node (node (lf 12148121765) (lf 1116991671688036404) (lf 12148121765) (lf 12148121765)) (node (lf 1477237857281687560) (lf 792716001010696212) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 16577847487) (lf 963870384875814966))) (node (node (node (lf 1155211) (lf 864785690750451736) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 105559827939392) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 7674593220167616217120) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 12013756563) (lf 1035926877187244060) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 792708304429285384) (lf 105015777091751) (lf 105015777091751)) (node (lf 57731273498697) (lf 999913473465630800) (lf 57731273498697) (lf 57731273498697)) (lf 3359079)) (node (node (lf 10805829787) (lf 8486313016404165951532) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309487) (lf 76972793430028) (lf 105015911309487) (lf 105015911309487)) (lf 141303419117745) (lf 102258473926667)) (node (node (lf 12416508069) (lf 9150620987438333214772) (lf 12416508069) (lf 12416508069)) (node (lf 1663117) (lf 936836688792256532) (lf 1663117) (lf 1663117)) (lf 3227907) (lf 1080966174210916410))) (node (node (node (lf 647179) (lf 105557948629016) (lf 647179) (lf 647179)) (node (lf 11879702701) (lf 131948912312392) (lf 11879702701) (lf 11879702701)) (node (lf 14967070935) (lf 7674737335355692335136) (lf 14967070935) (lf 14967070935)) (lf 3359035)) (node (node (lf 84023517546408279781031942) (lf 102261024309276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 8191029983444245594120) (lf 136902151184567) (lf 136902151184567)) (lf 131407546245323) (lf 3539313)) (node (node (lf 53330676293649) (lf 9150449846254446313516) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 828750301761896460) (lf 106115691389089) (lf 106115691389089)) (lf 2023543) (lf 126452897726492)) (node (node (lf 90068884478223274941366282) (lf 963870382527004726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 114356189265940) (lf 14027448519) (lf 14027448519)) (lf 3195149) (lf 9328918600))))) (node (node (node (node (node (lf 286725) (lf 117656804687958) (lf 286725) (lf 286725)) (node (lf 129205167038635) (lf 8486484158687564480566) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 828750302432985110) (lf 16040714443) (lf 16040714443)) (lf 3244303)) (node (node (lf 81605370723245044590002182) (lf 1053947873035026456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 1080990361923141704) (lf 11879686289) (lf 11879686289)) (node (lf 14967038111) (lf 936836690403262496) (lf 14967038111) (lf 14967038111)) (lf 3244351)) (node (node (lf 963870385950048390) (lf 105557948629020) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688377) (lf 6272613635771236352008) (lf 16711688377) (lf 16711688377)) (lf 1071986469458690250) (lf 3252619)) (node (node (lf 10805821584) (lf 8855401020266358947884) (lf 10805821584) (lf 10805821584)) (node (lf 141300197695665) (lf 6272631652368769122316) (lf 141300197695665) (lf 141300197695665)) (lf 7986798647) (lf 131948911755275))) (node (node (node (lf 1409359877) (lf 131950724382816) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511147) (lf 102261292859450) (lf 103915728511147) (lf 103915728511147)) (node (lf 131955422773392) (lf 7305703369191469744150) (lf 131955422773392) (lf 131955422773392)) (lf 3490073)) (node (node (lf 1187857) (lf 126450683117592) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8634112174264247173210) (lf 12148170915) (lf 12148170915)) (node (lf 1603338648727339044) (lf 936839988938145830) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457353)) (node (node (lf 120409073901723) (lf 136347495497756) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221098) (lf 7453250292487068925960) (lf 855787295844221098) (lf 855787295844221098)) (lf 13503521126143666798638) (lf 94567328481304)) (node (node (lf 12013854883) (lf 819754094670823476) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 792710507210866700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 25233924200) (lf 963869285364187188))) (node (node (node (lf 9739988966106397196292) (lf 102258473926680) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 105559559307328) (lf 3288719399) (lf 3288719399)) (node (lf 16577650839) (lf 7453250302382673575962) (lf 16577650839) (lf 16577650839)) (lf 3309863)) (node (node (lf 14026940553) (lf 1053936877918584860) (lf 14026940553) (lf 14026940553)) (node (lf 103366442524850) (lf 5534653800828964536328) (lf 103366442524850) (lf 103366442524850)) (node (lf 135805726941351) (lf 108864000032838) (lf 135805726941351) (lf 135805726941351)) (lf 3277151)) (node (node (lf 1302559) (lf 126450683117596) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 720652908340871180) (lf 35738356211743) (lf 35738356211743)) (lf 1974385) (lf 131950455947288)) (node (node (lf 10847144907794593103878) (lf 8486484157588052852788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328519692063694858) (lf 82470351585300) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 140753998954686) (lf 100064887078966))) (node (node (node (lf 9887580933094851559428) (lf 1080958476085461016) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819226791) (lf 1053947873035321408) (lf 12819226791) (lf 12819226791)) (node (lf 122060489179290) (lf 765699904562872352) (lf 122060489179290) (lf 122060489179290)) (lf 3326257)) (node (node (lf 29138736029701) (lf 100060390408220) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802505322663) (lf 999873890375335944) (lf 135802505322663) (lf 135802505322663)) (lf 62129454227529) (lf 3457387)) (node (node (lf 12819095707) (lf 819749696892747820) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 6493929530858903093260) (lf 12819292335) (lf 12819292335)) (lf 1153054011731607728) (lf 117653515763723)) (node (node (lf 12416589989) (lf 837769592691966006) (lf 12416589989) (lf 12416589989)) (node (lf 5436465227) (lf 90166933094420) (lf 5436465227) (lf 5436465227)) (lf 3482023) (lf 963875882433953856)))) (node (node (node (node (lf 548875) (lf 119853210615815) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 1035927976699232310) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 8191075027137100775446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3178773)) (node (node (lf 1433745) (lf 6443040792) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 8486484176279750525014) (lf 12953460881) (lf 12953460881)) (node (lf 6510223393) (lf 7010528450110397169700) (lf 6510223393) (lf 6510223393)) (lf 3375425)) (node (node (lf 13745439023113) (lf 105559827677212) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 7305631303900850290696) (lf 34638576050203) (lf 34638576050203)) (lf 1071985919098699946) (lf 3449251)) (node (node (lf 12886220944) (lf 8855419034664868462636) (lf 12886220944) (lf 12886220944)) (node (lf 9445602264933595545760) (lf 738667311682322444) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16712130775) (lf 136348770959388))) (node (node (node (lf 2483200005) (lf 128649974808587) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 963872581281824826) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 7674737329858134196246) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 2214731785) (lf 1053968763756265496) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 131948912345184) (lf 12282388627) (lf 12282388627)) (node (lf 1892455) (lf 7453376411968333201450) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 981886983952621706) (lf 1080981565829988380) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 855786745484361882) (lf 936849886690279432) (lf 855786745484361882) (lf 855786745484361882)) (lf 16175194347) (lf 102263909990424)) (node (node (lf 8338730055520019054755) (lf 837768493180338228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200121478) (lf 7453376395475658784780) (lf 126458200121478) (lf 126458200121478)) (lf 1941693) (lf 98962757812235))) (node (node (node (lf 9740205143287027277830) (lf 119852807454744) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 1116998268757803072) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568553853078) (lf 6125057710773940551712) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244331)) (node (node (lf 7674638256168252833928) (lf 837768490630152220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 6272523563778688778248) (lf 1499191) (lf 1499191)) (node (lf 1108016365720846502) (lf 891817186803892286) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3514795)) (node (node (lf 6375612447) (lf 1080990361923141660) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 792710503452540940) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 62129454063665) (lf 94560953008139)) (node (node (lf 12282290339) (lf 1035926877187604532) (lf 12282290339) (lf 12282290339)) (node (lf 15772377291) (lf 909811792090447892) (lf 15772377291) (lf 15772377291)) (lf 2105585) (lf 963872580610506763))) (node (node (node (lf 94567664820362) (lf 100062001020952) (lf 94567664820362) (lf 94567664820362)) (node (lf 62126769446959) (lf 981902372551442504) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826911) (lf 8781442900588476366880) (lf 1826911) (lf 1826911)) (lf 3473717)) (node (node (lf 47830836387863) (lf 100062269456412) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 6124994647185017716744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61030076801099) (lf 3285391)) (node (node (lf 14966841503) (lf 837764095133827116) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 6051225687487578062860) (lf 35738356162593) (lf 35738356162593)) (lf 811059) (lf 9060483100)) (node (node (lf 101166882275492) (lf 981884780365283382) (lf 101166882275492) (lf 101166882275492)) (node (lf 5302214727) (lf 93465468026900) (lf 5302214727) (lf 5302214727)) (lf 3178761) (lf 1080969472745799744)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035947770391609434) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1035927976699265078) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192777) (lf 6493992586751244533782) (lf 62128917192777) (lf 62128917192777)) (lf 3162391)) (node (node (lf 1695883) (lf 119853210615832) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 1080981565830070358) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7181475939) (lf 7010555471708161441828) (lf 7181475939) (lf 7181475939)) (lf 3522881)) (node (node (lf 1269787) (lf 1116998268757737500) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 720650714149552136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1974509) (lf 3187075)) (node (node (lf 2886000675) (lf 1053936877919010860) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 828755799320117260) (lf 6644359235) (lf 6644359235)) (lf 2023607) (lf 94564442800139))) (node (node (node (lf 319495) (lf 136348502524004) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 102261293056058) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 936831192845123606) (lf 52232641372183) (lf 52232641372183)) (lf 3440925)) (node (node (lf 5436088337) (lf 810742494416699420) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 1117024657037197408) (lf 29140480991253) (lf 29140480991253)) (node (lf 56631493189671) (lf 909828291610361904) (lf 56631493189671) (lf 56631493189671)) (lf 3178833)) (node (node (lf 18143888236557) (lf 1053962166686400540) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559221) (lf 855758702970912776) (lf 12953559221) (lf 12953559221)) (lf 16175194287) (lf 119855827861528)) (node (node (lf 55528894275589) (lf 864790090944610356) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259986953) (lf 909804097522712588) (lf 57729259986953) (lf 57729259986953)) (lf 17248936127) (lf 837769595309211702))) (node (node (node (lf 221195) (lf 128649974218776) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 8486484164185122619456) (lf 7449600047) (lf 7449600047)) (node (lf 6107521051) (lf 6272640670563140157472) (lf 6107521051) (lf 6107521051)) (lf 3440941)) (node (node (lf 1812127763) (lf 981883680853491740) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 693629111150739464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076870067985174806694) (lf 936857581124190278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 4228112407) (lf 8043591158634331406380) (lf 4228112407) (lf 4228112407)) (node (lf 12953575607) (lf 909804095509004300) (lf 12953575607) (lf 12953575607)) (lf 141303419363537) (lf 100059182235659)) (node (node (lf 127005875298467) (lf 1035926877187637300) (lf 127005875298467) (lf 127005875298467)) (node (lf 15906513099) (lf 101165807435796) (lf 15906513099) (lf 15906513099)) (lf 17248952513) (lf 102261292744715))) (node (node (node (lf 647185) (lf 981886979388424216) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 6711672904) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 105784551419033653416149022) (lf 7305766425083811184672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408183)) (node (node (lf 84022336846697872777953286) (lf 1116992771199516700) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719541) (lf 7305586267904576503816) (lf 106115288719541) (lf 106115288719541)) (lf 1630363545429098538) (lf 3441009)) (node (node (lf 53328528777233) (lf 8043645201829859950636) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421881) (lf 7674539165976971395084) (lf 106115691421881) (lf 106115691421881)) (lf 2023603) (lf 9060515868)) (node (node (lf 1400875) (lf 1116992771199664182) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 936857579513495572) (lf 7449731143) (lf 7449731143)) (lf 3293449) (lf 119855827861576)))) (node (node (node (node (lf 1335435) (lf 126452897726560) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458404) (lf 864793389479493690) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716465226540187664) (lf 6494019608349008805910) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293463)) (node (node (lf 1433759) (lf 126450683084824) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 1053962166686449754) (lf 3557187603) (lf 3557187603)) (node (lf 15504007331) (lf 891802893152731172) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 85232590831888008332066826) (lf 6711476252) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 7305658325498614562824) (lf 103916399583387) (lf 103916399583387)) (lf 62129856929895) (lf 9059893259)) (node (node (lf 11476967587) (lf 1080958476085919788) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 7674611223571009454092) (lf 56630687883331) (lf 56630687883331)) (lf 2039929) (lf 1116987274916986924))) (node (node (node (lf 1368199) (lf 1117024658043895920) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1080966172667314234) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14967038151) (lf 828750302701420570) (lf 14967038151) (lf 14967038151)) (lf 3162407)) (node (node (lf 11879456909) (lf 981879282806915100) (lf 11879456909) (lf 11879456909)) (node (lf 169328347742228) (lf 1117021358502264932) (lf 169328347742228) (lf 169328347742228)) (node (lf 131407143526599) (lf 909823888732012592) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)) (node (node (lf 18143888187405) (lf 126450683084828) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 936823496263729160) (lf 1564735) (lf 1564735)) (lf 16040943791) (lf 6442647563)) (node (node (lf 98967590576290) (lf 8043744285419708792884) (lf 98967590576290) (lf 98967590576290)) (node (lf 1477237857751474184) (lf 101165136265236) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 16577716415) (lf 100064618610742))) (node (node (node (lf 1269899) (lf 981879282806915096) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1035933474257371200) (lf 16040468655) (lf 16040468655)) (node (lf 14899962058) (lf 8191102054232423186464) (lf 14899962058) (lf 14899962058)) (lf 3211569)) (node (node (lf 97866870866067) (lf 1053941275965161500) (lf 97866870866067) (lf 97866870866067)) (node (lf 105015777091735) (lf 101164196724744) (lf 105015777091735) (lf 105015777091735)) (lf 66528037642343) (lf 3408231)) (node (node (lf 10805829783) (lf 9150395803058917769260) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 1071933684510261260) (lf 105015911309471) (lf 105015911309471)) (lf 1153054011731837136) (lf 105557411463179)) (node (node (lf 11208532105) (lf 9150639001836842729524) (lf 11208532105) (lf 11208532105)) (node (lf 1941713) (lf 999887084514967572) (lf 1941713) (lf 1941713)) (lf 3252619) (lf 1080966172666970123))) (node (node (node (lf 385031) (lf 963875879145439256) (lf 385031) (lf 385031)) (node (lf 132503030849709) (lf 136347495694408) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245099679) (lf 8191246169420499304480) (lf 122610245099679) (lf 122610245099679)) (lf 3391803)) (node (node (lf 118209782145171) (lf 102261292744732) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 675614717875765256) (lf 16711622839) (lf 16711622839)) (lf 131407411962059) (lf 3359091)) (node (node (lf 87045020344130017658339344) (lf 94564443029548) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 7010483400919983849484) (lf 106115691323553) (lf 106115691323553)) (lf 8121147495) (lf 126450682527755)) (node (node (lf 90068884532267569981440010) (lf 8486466144289054965814) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 130849266532372) (lf 14966989007) (lf 14966989007)) (lf 3244301) (lf 9060515912))))) (node (node (node (node (node (lf 548869) (lf 117654455762955) (lf 548869) (lf 548869)) (node (lf 102816082649251) (lf 8634058111277509328950) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 7010483406417541988374) (lf 14966972615) (lf 14966972615)) (lf 3260687)) (node (node (lf 1187979) (lf 1080969471201902616) (lf 1187979) (lf 1187979)) (node (lf 16174686381) (lf 1117019159478976584) (lf 16174686381) (lf 16174686381)) (node (lf 1004422578034032798) (lf 8781587015776552484896) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309887)) (node (node (lf 963870386419851398) (lf 963875879145439260) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1116998273120780468) (lf 6493974564656153624584) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1071986469458690218) (lf 3375481)) (node (node (lf 12886220958) (lf 9150548925446248644652) (lf 12886220958) (lf 12886220958)) (node (lf 141300197695649) (lf 7010501415318493364236) (lf 141300197695649) (lf 141300197695649)) (lf 7986667575) (lf 131950724382748))) (node (node (node (lf 2483101701) (lf 136348502524000) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1053944574500208698) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 792716004769005590) (lf 6107619411) (lf 6107619411)) (lf 3162395)) (node (node (lf 1140957193) (lf 128649974808600) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 9150666044325327929434) (lf 12148170899) (lf 12148170899)) (node (lf 1603338648727339044) (lf 7010555475006696325162) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490121)) (node (node (lf 120409073868947) (lf 981902372551442460) (lf 120409073868947) (lf 120409073868947)) (node (lf 855787295844221082) (lf 7305703361494888349704) (lf 855787295844221082) (lf 855787295844221082)) (lf 13503521126143398363182) (lf 98965106622488)) (node (node (lf 15235080355) (lf 9150404814656219037748) (lf 15235080355) (lf 15235080355)) (node (lf 127008023109831) (lf 891813890684928012) (lf 127008023109831) (lf 127008023109831)) (lf 140754200477880) (lf 963869282075574283))) (node (node (node (lf 79791760533807327459983364) (lf 105557411463192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 105559827742784) (lf 4228259887) (lf 4228259887)) (node (lf 135804653068487) (lf 909828290133966874) (lf 135804653068487) (lf 135804653068487)) (lf 3326247)) (node (node (lf 11879587985) (lf 1080958476085461020) (lf 11879587985) (lf 11879587985)) (node (lf 101167217918116) (lf 5682227753418909384712) (lf 101167217918116) (lf 101167217918116)) (node (lf 131407143297191) (lf 114361558171728) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 2214846491) (lf 128649974808604) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 738667307118788620) (lf 34638576148527) (lf 34638576148527)) (lf 62129856913489) (lf 131950724382744)) (node (node (lf 10847144912192639614982) (lf 8855419039062914973748) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233317385788735498) (lf 765696601867108372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140753462083774) (lf 1035927978913873974))) (node (node (node (lf 9887652990688889487364) (lf 1116987273641295896) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 1080969471202197568) (lf 16040452263) (lf 16040452263)) (node (lf 794715) (lf 7305703374689027883040) (lf 794715) (lf 794715)) (lf 3375413)) (node (node (lf 10182728842672787832836) (lf 963870381587218460) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 74773770174472) (lf 135801968320663) (lf 135801968320663)) (lf 66527500738633) (lf 3539307)) (node (node (lf 14966579355) (lf 9150404810258172526636) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 828744804203675660) (lf 12819292319) (lf 12819292319)) (lf 1153054011597390000) (lf 119855827861532)) (node (node (lf 12416491657) (lf 9150422830154240180278) (lf 12416491657) (lf 12416491657)) (node (lf 5436465223) (lf 91266444738580) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 105559559241739)))) (node (node (node (node (lf 286739) (lf 119856096346202) (lf 286739) (lf 286739)) (node (lf 8633913991695816810634) (lf 1053942375477149750) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1712209) (lf 720658410730946582) (lf 1712209) (lf 1712209)) (lf 3195157)) (node (node (lf 1695889) (lf 6711476248) (lf 1695889) (lf 1695889)) (node (lf 16174817457) (lf 8855419057754612645974) (lf 16174817457) (lf 16174817457)) (node (lf 1585320401457250336) (lf 7305676355290286866468) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408193)) (node (node (lf 18143619768329) (lf 1035933474257109020) (lf 18143619768329) (lf 18143619768329)) (node (lf 1414164371814629418) (lf 7453205256490795139080) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16175177963) (lf 3473785)) (node (node (lf 1335331) (lf 9150566939844758159404) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 8781388846397831544844) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16712130743) (lf 810742494416699403))) (node (node (node (lf 1105927) (lf 131950455947364) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 8855401027962940342330) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 8191246163922941165590) (lf 52232641470535) (lf 52232641470535)) (lf 3293467)) (node (node (lf 3288473609) (lf 1080990361923141656) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 136347495727200) (lf 12550824099) (lf 12550824099)) (node (lf 61029942616135) (lf 7674737340853250474026) (lf 61029942616135) (lf 61029942616135)) (lf 3260747)) (node (node (lf 981886983751221386) (lf 119853210615836) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953559227) (lf 101164197412872) (lf 12953559227) (lf 12953559227)) (lf 16175194343) (lf 105562176487448)) (node (node (lf 1351717) (lf 9150422829054728552500) (lf 1351717) (lf 1351717)) (node (lf 1035945575865442438) (lf 7674737324360576057356) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 17181802684) (lf 1035926879402246196))) (node (node (node (lf 9664798854) (lf 6442680344) (lf 9664798854) (lf 9664798854)) (node (lf 7449468971) (lf 8043744292016778559552) (lf 7449468971) (lf 7449468971)) (node (lf 2040023) (lf 7305649331493499338784) (lf 2040023) (lf 2040023)) (lf 3260715)) (node (node (lf 1204243) (lf 864790088797028380) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 6493884492663606050824) (lf 34638307680295) (lf 34638307680295)) (node (lf 1071983720075411622) (lf 909831585313407038) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375461)) (node (node (lf 2080595991) (lf 1117019159478976540) (lf 2080595991) (lf 2080595991)) (node (lf 11732412989545260630046) (lf 101164465160204) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1657386792662138960) (lf 98965106622492)) (node (node (lf 15503515811) (lf 1053941275965521972) (lf 15503515811) (lf 15503515811)) (node (lf 129207314800843) (lf 936833390257324052) (lf 129207314800843) (lf 129207314800843)) (lf 2105537) (lf 102261024309255))) (node (node (node (lf 139275) (lf 1053942375476805656) (lf 139275) (lf 139275)) (node (lf 62126769446957) (lf 117654187327560) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690034775) (lf 891813892027105312) (lf 53332690034775) (lf 53332690034775)) (lf 3506485)) (node (node (lf 47832447000599) (lf 1035927976698888220) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 6272568599774962565128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61030076604459) (lf 3309935)) (node (node (lf 18143888220177) (lf 8855274919476792344620) (lf 18143888220177) (lf 18143888220177)) (node (lf 175926223028272) (lf 6272586616372495335436) (lf 175926223028272) (lf 175926223028272)) (lf 679987) (lf 6442680331)) (node (node (lf 96768164659336) (lf 100062001168438) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989323) (lf 96764002959380) (lf 6375989323) (lf 6375989323)) (lf 3211529) (lf 1080969473014235200)))) (node (node (node (node (lf 1204359) (lf 6711672839) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1080963973644058678) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 738672809240461334) (lf 53331750363153) (lf 53331750363153)) (lf 3211543)) (node (node (lf 1302663) (lf 1035947767908483096) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 1080981565830103126) (lf 1466419) (lf 1466419)) (node (lf 6778806339) (lf 7305703376888051138596) (lf 6778806339) (lf 6778806339)) (lf 3547567)) (node (node (lf 50031738724379) (lf 117653516124188) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559979) (lf 6272631650169745866760) (lf 105016045559979) (lf 105016045559979)) (lf 16175177901) (lf 3219847)) (node (node (lf 3422871587) (lf 1080958476085887020) (lf 3422871587) (lf 3422871587)) (node (lf 6644392003) (lf 7010528436916257636364) (lf 6644392003) (lf 6644392003)) (lf 16577781975) (lf 94567328907308))) (node (node (node (lf 581639) (lf 1117019160485757030) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1035930175722487866) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104422856248672326) (lf 999881587628425238) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3244321)) (node (node (lf 5436219409) (lf 819749693805658140) (lf 5436219409) (lf 5436219409)) (node (lf 169328347856932) (lf 1080990361923141732) (lf 169328347856932) (lf 169328347856932)) (node (lf 61029808136231) (lf 7305766433879904206896) (lf 61029808136231) (lf 61029808136231)) (lf 3244369)) (node (node (lf 2214830107) (lf 1080983764853276700) (lf 2214830107) (lf 2214830107)) (node (lf 12953559213) (lf 7674737322161552801800) (lf 12953559213) (lf 12953559213)) (lf 16040943847) (lf 119852807421963)) (node (node (lf 10773348923200854310916) (lf 963869282075738164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 720658405899026452) (lf 57729796874249) (lf 57729796874249)) (lf 17248805055) (lf 864791193073483830))) (node (node (node (lf 352267) (lf 131948911755288) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 8634058116775067467840) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 7305658338692754096160) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 10403111059) (lf 98962489376796) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 720650709317615624) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 62129454243941) (lf 999907975907491910) (lf 62129454243941) (lf 62129454243941)) (lf 3506533)) (node (node (lf 6375596055) (lf 810742497369554988) (lf 6375596055) (lf 6375596055)) (node (lf 12953575599) (lf 936825693675880460) (lf 12953575599) (lf 12953575599)) (lf 132507191877809) (lf 100064886702108)) (node (node (lf 8486322024707295297670) (lf 1116991671688265780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027415693) (lf 855771894291628052) (lf 14027415693) (lf 14027415693)) (lf 3187075) (lf 1035930177937129530))) (node (node (node (lf 253963) (lf 102261024309272) (lf 253963) (lf 253963)) (node (lf 11216124835161333678096) (lf 126450683084872) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12913153249393756454942) (lf 855771897110446112) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424567)) (node (node (lf 84023517438318590189256710) (lf 102259413696540) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639157) (lf 7453160220494521352200) (lf 12416639157) (lf 12416639157)) (lf 1630363545428901930) (lf 3457393)) (node (node (lf 53330676293661) (lf 864785692898099244) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 6125039685380314759180) (lf 106115691421873) (lf 106115691421873)) (lf 1859763) (lf 6711115787)) (node (node (lf 58827831877675) (lf 8043744286519220420662) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 108858631045140) (lf 7449862223) (lf 7449862223)) (lf 3326217) (lf 119856096297032)))) (node (node (node (node (lf 1335443) (lf 126450683084811) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458380) (lf 864793389747929146) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298454544) (lf 828755799991205910) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326231)) (node (node (lf 1695903) (lf 128649974775832) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 1080983764853325914) (lf 3959873587) (lf 3959873587)) (node (lf 15772442787) (lf 936838889426518052) (lf 15772442787) (lf 15772442787)) (lf 3260743)) (node (node (lf 85232590957989897410068490) (lf 126450682888220) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 747672311913824264) (lf 105015911276715) (lf 105015911276715)) (lf 62129856929871) (lf 9060483083)) (node (node (lf 12013838499) (lf 1116987273641754668) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 765688909446594572) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 206716307161192) (lf 819754097288069172))) (node (node (node (lf 1630343) (lf 94560953008152) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1116994970223149114) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967038103) (lf 7305631313796454940698) (lf 14967038103) (lf 14967038103)) (lf 3211559)) (node (node (lf 14026940557) (lf 94564442800156) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 1117024657037197412) (lf 101716973740197) (lf 101716973740197)) (node (lf 131407143526567) (lf 936845486496284720) (lf 131407143526567) (lf 131407143526567)) (lf 3424599)) (node (node (lf 2214830101) (lf 128649974775836) (lf 2214830101) (lf 2214830101)) (node (lf 35738356244535) (lf 999873891047030792) (lf 35738356244535) (lf 35738356244535)) (lf 16040911055) (lf 9328918552)) (node (node (lf 1368103) (lf 963869282746941492) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 891795194289242132) (lf 1663051) (lf 1663051)) (lf 16040845503) (lf 100062001020939))) (node (node (node (lf 1400971) (lf 94564442800152) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 1053947873035288640) (lf 11745452199) (lf 11745452199)) (node (lf 14899962010) (lf 747685506053357600) (lf 14899962010) (lf 14899962010)) (lf 3244337)) (node (node (lf 29138736029715) (lf 1080962874132037660) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107859607) (lf 891787497707831304) (lf 101717107859607) (lf 101717107859607)) (lf 62129454243913) (lf 3457383)) (node (node (lf 12819112095) (lf 7896026213243641315372) (lf 12819112095) (lf 12819112095)) (node (lf 12819325111) (lf 5903633720499123699724) (lf 12819325111) (lf 12819325111)) (lf 1153054011731837104) (lf 9060286492)) (node (node (lf 12416589991) (lf 9150666023434607001652) (lf 12416589991) (lf 12416589991)) (node (lf 1712269) (lf 87967909806100) (lf 1712269) (lf 1712269)) (lf 3318163) (lf 1080966174479351866))) (node (node (node (lf 385055) (lf 105559559241752) (lf 385055) (lf 385055)) (node (lf 16174686383) (lf 126450683117640) (lf 16174686383) (lf 16174686383)) (node (lf 14967070927) (lf 891800694129475616) (lf 14967070927) (lf 14967070927)) (lf 3440955)) (node (node (lf 118209782210711) (lf 1035930175722176540) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 5903651732698609958920) (lf 12953526453) (lf 12953526453)) (lf 131407411962027) (lf 3391859)) (node (node (lf 87046200935750735069642768) (lf 8043744281021662281772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744817) (lf 7305631306099873546252) (lf 141300197744817) (lf 141300197744817)) (lf 8121147479) (lf 126453166161948)) (node (node (lf 129204361732267) (lf 8855401025763917086774) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 6051252714582900473878) (lf 16040730831) (lf 16040730831)) (lf 3293453) (lf 126452897726536))))))
set_option maxRecDepth 524288 in
private def p26600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x402083c03b020d042601d8108820b00ec08241038076040a095c05d025504a602e8128825f017409743ad807e0eb21d4c03f0751338601e8ce09c5709a46de417d82fa0112714c05501a604cc08d4d9f804a02bc6cf860f8bde1c5c30780e68caf1be432b4e27815e367a712c03b02ba040232ec24701660db4139464b8cba192a6e5c151006a0b4c6e54e2388ce05fa1d7c03f075d388630c86848d0f14b4327c5cd0b8d18b6327862c8c8b3644317c6c70d0d0e3e317864487130e3c2d583888d671a2c35946278e2a189a70fc0d1021603d270ec05d02ce385a6bbc15d014533d66bb81fc8c0f017c67a41c5806a0712042c6070109360e0548d829c37032c70cc3fb0145385e0658e1587fa028a709c27f0145184e37686129bd3015c6d84601810a37a43004e118d3217b2707c6fb0d2e1a541b94e0d8c521a6a6c4c6ff0db9180e1c980851b12180a705c05b00c20f826f5c3931bd5361e6c380849acf092c6b34e098196381a355c7170d55381e02f82570145380601880850c021c542f68049000a35aa145c28b0145362638b86ab07811a760428d8901ed181604286010c0a1c5438285ed0d3a38041cf43d180c20f42702c03d04b2028a6fdc15100aa37ea701c54b0839380600380489bff10b46d84dfd85a635d26fdc0d505a636c26fcc02300cd37de2f8864c9beb02bc1f68de69be30f9401883931be137ce0188df187660e82305c60b010937be04286010e2a17b40244ded8062043c07b4deb89de0f1a6f4c7150d6a10726f3c3b50bbb00c42ee4de58c0202126f1c3b3083535ae6b581c48dff1c6437f85709bbf00c46ef4de18be2197a026c0310099377e01380449bbb043c05682451ae9376e0188d609bb30db413b4dd78916107a6bac0311b221b1c32281c3001e00146ba4d91806217d430e8d909b0f361c0e44dd58c3218aa328c6c70ca1374e05084249ba300ec0b5843f02051a8e34586a28c5f1b1c3174dcf8c060212680c085083e34043004db59a8e0dca0becdb502f937362f885fc9b97035407a41f980ae07e233ec7190cf9193e376864e845f194436385fe80db016c05e822f00d9351e38586908d871c64361467b9a8e19ea385c70d0e15182630480849b93042c15c4dc785360ae22f5c36f0bd619ea6e2c1d905d535566aa82b69b870a6c15b4dc189b233c26dfc67b0e361c1c2d04dbd87fe028a6ddc0b90bbd36e601d816905ba04026d6c29b1b5935de0428d770c95192638a86489b6f065425b81ca8c831c143204db58c6e17c638285f09b3f00d46cf4db3821e05f26d8c033010a362407d4daf8cb609da6d6c2b71a860c426d5c71b0cf536a6064818a9b4f014c10d80669b4b0adc6d1cd550b413686325865d04e9367e01280449aaf355c2d045fb8e2e17ea6b1cd6304e935be2b88d6f0d9d365602b8035032a36540fd863f1b3b1c5c3254d879b0e19026cdc0351b29360e0a38135010a019430087150bf118f6055821b04e9177e02d806c8baf18f432285d70bbe17b43508d829b33181404245dd810a180430285d70bba17b434e8d839b0601226cbc7050d3936560ca81c49b270e4c21a83a49b23011400180f49b1f17ec32ec7170cb936360308d8b87f2028a6c2cd850109186638286189b1318646c3c7050c0936163038d0f01e9198e2ef86629b07001c1d046158e2a18526c0c033004e02b40878d61808a02146b085ec9aff1bb43164d719ae218f26bec14f01e935ee38a863c8c531c5c31446998e2a1a626bcc0850c5235de38b8602825b0174096461b8c361bb43214d7581ea01146b9c6151ae31c542f64d6f8e361bf26b4c05f1ad134260308d089adb177c32246e18e321b826b5c645010a177c3044d6984c2083a6b3c195038535961398d63810a196c6b0c7150c011bde17e85a68bcb179437b413180ba04c233cc5cd0a5e170a2f4c5e90cf1350e6a1867a9abf06940d385789abb15f4270859e9a7334e433d4d5b853635662d18d578572355638486698e3219a22f1c70b0bc61a441b74d5384d60dba6a8c583073610da6a7c2a1058935362e885a69a97067c01045eb8bd61a326a4c17906e1351e2f5868d06e1351634686738e3619ca335c66b06e2178c3484d438e36199a6a0c299057134fe07782d69a7b108c2b14d3b8b12170a312c0db0af1179e2f386249a731c6c38346bd8e361af269bc32706520abc1064d358e1a19aa140c2930502028a699c01f094134c60d58263041934be2c380ef087134b6130820a9a57097c1064d298b96169a693c3270656017c0ce8261041908a60ce8229041534961a983269a47112406e4d2180c210041e84d1f84ea347631e87150cb5346e199832a9a33101c0b58449090d1a0e38a86829a2f173c68ac3370b5d344e047809f03090eae01f83ab0b2e0ea2688c69f1a1f1bb430d4d0d86620a8c16141a1812a026c010419f833e06842bc4d0b807e10041d44d0988060f42683c40b014534160b08486831b0304027c039009d061e0c6808b030d340e1fe84249a031c5435a4cff82c2061267ec3fb19f700fc1d54cf9807203140274cf787f60ea267ac263041d33ce0d1820a99e316842528cef8e121b4638c86d099db14642d74ceb898e3382674c57f0b45339e2c085a299cb09bc2a94ce3853e0cfc1874ce18346097c0eb4cdf84de087266ec39b0771) (q (ReplayFast.packedGroup 6 0x17c02e8b6f187604f45e34e9f87da3a7a6bbc06100be35da7a4c1bb047917a62c085e89e8f19f433a45e985ae168c2f487129e8b10941f04f4380c201742314b75827a04cc5ba4f419ae603d279fc1a9035615e279ec57903560caa79dc0570486182279cc3f1072612dc1d24f3781aa1a7279ac45f07a13cce02c83ef0d993cc612881591b313cbe05580b315913cb60b2832302513cae063815f01453ca6063816101453c9e20483ae9e4b095c1118f23833a082a542c4e709c62a12540c4dd09c213645404f2199de168278fc49509513c7678280a300ba0caa754cea909e93c6e2a88f198bca1c3a78bcec119cd3a3e747839e802b1acc00a4f1588121702789c0c901762d5a619cc31186612c460c4e1187ce0ecc70883a29e2310f42e084bd19f53c3e10a81f89e1b13bc6d04f0b898e075a6c7c02b1b1d3c2612d83688c2318442fe4f079bca17f2782c05f04c2028a781c5110a0d3c0606880d516853bfe2ec85ee8d3b00cc34e4df79bee07e277ec2171df706540fc4ef985120cdc28c8ef780d608ea325c24304e6192c0fc4ef58486064c10a81fa9de70fd425783a09b1f086c0338d8f04e93bc60b180d702113bbe21e8e6c9ddb100467d4eeb82ca0c8c13083689dd30c8c6964ee79a6a1a42772c35105520c92771c49309493b8636d86ce9dbf174c2d74edd8ba2395a76dc50f0b5d3b6625186d30dc53b5e2e885ae9dab19c415b4ed385460caa768c59b08993b3e19a85ae9d9b0a841634ecb866a0b12764c3cd08c53b1e33f8d351b8d3b161028d1a903f0f3422e477d8baa0a3c1c844f78efa207a145c05900ae13da13ec27d05153b0e29a80a29d83351c1b84ebf8dc61c2c2d14ebd84de087a75dc42708b13ae628c8eb7866616ba75ac65904413ace18c85ae9d6308142834eaf840a0c92756c29b06253aae02c80571d491df6235877c9d531c2c3714ea785060e2a752c49509f13a8e2c985c89d4300d43508d971ada366400581c49b1301641f886cc8977362425d4e9f87260ed474ec3a11c2338440244e9b82c2032470a4e99806610d43828d1101f53a5e30a85f8984b309c1da8c249d2b091c1b683489d27126c2824e91848e0db4304862f06913a3e70880469d1b035c7124e8b82c6035c0944e898a8e12bc291417d86da052c0be4e8782aa0b4c07a4e8588923932741c45d0259368610a81931b413a0624f80209cff12f426185789cfb12842bc4e7b8d460e7a67ac057049a0c3467a4e799ae207126e5c2d31b96186c0e1437f86ee0dfc2d74e778a66170273ac46f02fd39ce063818a9ce335c40e14e6f85420b0a736c407075d39ae2218cf69cd314442854e6786f20da2732c50f1aef14b4284455b807635da2acc55b0ab216ba731c0a700460112730c453023d397e2e785c29cbb05b41b44e5b8a2a17342d74e5984b605b470b4e578a2a16ba683c16d1a0d38ae0b4803b1c5539560e280130741394e12284b10a92148a683c2691a0d39462038449075d393e21e8e4d880e0ea2725c29b061d08ce11982310b5d392621e83a89c8f001c1cf4d1f848a12c42a48d1f0389391621a80fa9c8716dc2d74dd581ee375408e4e1f9c3e0da2720c1691c7f10fc0834e3d8a16127c0de4e3b86120da271cc19f037938de2f880489c6b102467d4e338bc2199a718c3e718f1387e13485c09c3702841b44dfb8b2617026fcc269047310240514235847216b411a4df58b6a14226d0c2431b4207ea6f9c5110b5d1bf60af837b03151b0636086fc9bdb18546be4deb86120dac1b44de58be201126eecdf70089183e012860f00893766289823a8c2318440734dd7808a35cc6be4db78bfa01926cac10f1af90bc622183a885d30ba42ba82f09ad700d46b54d87806a361a6c9c0591be9175e01b85d69b0305246c0471b87d2375a38cc2471bb11c5e02c8dea8e2b09446fd470d806e36da382c3ef1b251c0e0a48e1e8e0300fc70d46f9829237b2378c1491bb91bbe1f38df28ddb014c6fc46e984963652024c031009101160188044809700c402540478062011a08dc0550235070e01a81c280cf014c03341fb80ae07ea08ec0550239047e02a811e874300dc1d043c380b20f0a1cfc037073d0e9601b83a4874700dc1d141c7806a071a0e5c0350395072601a81c881f700cc07d40f7806603da07cc03301f103d601980f4878301641e043c580b20f12032c05300c901a6029806883fb015c0fe43c780b20f1a35fc70d0d7d19de38686768c471c3431146d38e1a1b4a329c7190ca518ce38c86328bb71c142ed46118e0a1842366c7151bc91aa638a86e88d2f1c5435446958d2e1a52338c6970ce1196634b86588d971b3436546c18d9a1b02353c6cd0d4d1b9637c86e48dbf1be436f46a58df21a9236ac6f90da9178638d85e08db71c6c36d468b8d161bc2364c68b0d911aee34586ba8d8f1b1c37746c58dda1b1231cc6ed0c71176638b85d88c771c5c31d45718e0615c237ec7010ae1178637e8570802b178400a45db8bb600522ecc5d9002905f6056803102f938be1868151049a0d226b3c0351acd35f606a80331af938a60a38e289a63017c6984d2b80be34aa696c05f1a5908a602f822899ef00fc67b4e2d8192340a675c03d19d5075e01e81d68423017c108420b80be082a106c05f0419083e02f820e99e7017c67941018076) (ReplayFast.packedGroup 6 0x30c27d2c4170e8a0edc01f8bf69ea700fc01d8b3998122c7e0868bd8907b125441ccf7b0b4920be1e685048e9f11ac3904745807e105c01c8097011212340c28b0c8e3b06447cd441781e2105420b883d0762169438486d10766025c0448039165e335c573882f0e8a042c60f818b070e128c3a784951071105e20884170b9a03c459c845100720ec41d9851519ae2b9c068842d007a2c7c207855d0fd6307c0a4810b0e3a09442df8b3499ab164466a4f3780b2180a74ec393078135460a78f369913025c00b812a984b19a415b4c118926128a563cf530b491d3e2d78097011200e400b8f771d9e0e0419b85df02521d3c3bac77515ae2b0c09a8ad48eeb1dd4564813915fd1dd609e8133158d1d3e3c4874f0e96169438487750da22f5e0d984aa8c231844032471d8e3a1a723dbc4930d8119ae3358dc681e3113c0784743807e00e457383b115bd03c63a187b717ae03c22ebc2fd1f3d03c664487b7012e31dc044818b01e23094058803f007a00ec6068c0f181230041f384b30bae34a460881c49a53004c0028e9c9823094c1288c110b7e301a644c7b7012e31dc044818b007600e46448c2515d532263db874317af2f5c07787f297af1edc2c48d2905fa1ee23dbc09718ee02243a1818b01e216246948c89183e2f5c66b80ef05fa1eda66dc5bf05e5335e01f803b00722bf41d88af4991300fc01d83b7076630c40878c7e983f00fc01c8b1507622c3241cc5150a2220e25dec4990d811d0e7cf80f10e62162463b809701121cec0c5874519aa113c6a88b39007e0bf42468743076e31fa59fc03b00722ef22e9c1f7183d0bee2c782fb0ba52ce601f8039167e335c1db8b38967f0ecc1d88b3e98ef16247b347458e7610543a241c19bbe17b40e086cc98533b547714bbd95ca2ef456e803b00722bce0858af2977b00ec572803916112b96572810f02222ef2572cbd5021a3012401c1cb0c3603ea3f6caf902162b8a3f5c097011206123f4c09b0112145421247bd807600e457d87bd16251f96182818a8f7b042c57240f18b123d9c63b8c2918ee03c47cf82fd0b123d9c3db87bd02f2162404d8089007e00ec01c844f10061fe40778af915ea10941cd8cd510391ef62c48f9f1ece0bf463b87b701e21ef43f5803f007600e422787e50fc603bc7d247bd9f3e16247b382fd18ee1edc66a87e90fda026c044803b089e1f943f1842501de139461a47b78f7a05e43db4c7781e2025c04485891f3e3d9c0c582fd013600fc01e803916062c545888b0d096631dc3e38cd5084931de2c48f9f05fa025c0448f67031603c401c8b130e8600fc5868b15007a2c0c259803b15d60b4c0778b0b0b7e134c22788088e8700e401f8b0d162a00f458184b300762bac394874305a6134c2df8b0a977300fc01e803b021e04445dc8bbf09662f12612c7f90e6205e43f14bc185a631da3ddc10f02222f02078c097011216247cf8f6703160bf404d803f0076113c078842519aa336c3dd881d0e861fac3e3880902f203bc60783b518111eee66d809b0112109404b818b007e00ec61287bb181e30c41cd8d5117af200c0bc87e48f77336c04b808903163e9c01f803d1912317c63f84b70736354464587bb021a16fc1698bd6984b025c044818b007e136c1da8c251f4e2f6408687409f4f043c614c73b0e5e05dc3904c25876a136c01f803d007630bc6048c330aae16fc6128c2906da1fa266dc0970112062c01f803d00761fe439887e30f721fcc3ff817901de300460784b31811335601f803d0a5e134a078c0970112062c01d8cd501e21fe439887e30f721fcc0bc80ef1815335601f803d0076336c6528cd5186a321408787291aa20b4c26985bf19a103c604b8089031600fc01d83b5185a31ec056810f0e761cbc394873317ea05dc078860e9f4b0e6c57a4fa3866216ba337cdc30cde1b2c2474fa1807a00ec1af82a905e53e7e2c48d289aa31d0c398839b0e651b062c186c11aa13e762f9869f07660e7c00380469d2b052c74a4f9b848a35aa7ccc5d7038935166a283709f2f084410682a91f2b0ccc1934f938886040a7c8c1911c6f094c0e2441b883638dc35b40b98172013a286c49b0a1939de2e68e769f1f027c047818a9f1b14e424d84ca9f1716542e146b18786148c36386b09f13115c08f4f8782b209541a740d5829e035407d4f858066055c30440bb8176177a2b2c24b039515862b085a90ac93e0e0aa80fa9bab053c06a8133021637527c0c1791eff3b042d24f7d87a20f82772c32f1dc93dee3848f798da2128a7bbc32f0b5d3dd62978f738b2217027b8c57d0b3d3dbe2cd85789edb12542514f4b8b2a0d547a54f6b88ba3bb42264f6982be3c127b3c3050ba53b6624a8ed909e53d9615382c89ec7147424c84f29ec3162c2e9c5d30b4d3d7e24a84a51dab3b5436c4f5d83760b2a73cce7900913d6e19e86798b2219e27acc33d0b853d562c585a68ee33d543b884691eaf3d547a1880e9aef143c6bb4f5588d63d0c233876a97932f545e48135169d3d4e38486691b8d3d462528f4f8daa19b27a6c29901c60ae26d7cd891b5d2e8610c8215174132565c3821719292f4624a84a4978f07dc02f8bc71e9a04d409c8bd09e9b2f1c02d805f169604cc5bc4d3f8b0e34fa7a5c5cf0b893d2619c8f48987707dc18984f50d031b943404bc780b6))) (q (q (ReplayFast.packedGroup 6 0x10d4399460f82ae10a621a80f688233ddc09442259a8e1692036c7eb00d905fe137837280db05fc011803f00da31bc1128c67082200fc0128b7f014e183c6db803f16fe029c7a984288c1f00fc5bf80a70076302401e8c571ea600947d2860f18ea18460aa88348c1f005c04b8129061200fc7968c610c1e08640f28c4e8c1f00f401f8c57032a092c0538ddd03f10896011803f007601b460480d1007a315c0bf8f53012e005c71382450bda192430a8e8718ea08943078b7f1f4a3cb40948c6106123bf2307c17f00da104601f8c7f076e0f7c63d4225807e00ec60480d11ea600f46cf8c5680db1044036822502fe008c01d803f185a034408880ad0c1d17be056804480db08940bf8023022202b404b8089007e00f401d8017027a04cc2f78ca1185a2ebc62481490bbe04a410983090c2201b41138c9b195e377c0c8824b1bed184600b809702520c2401d803f185a00f46508cb90d82389c6fe85ed199619247968efb195d17be0bf803f00760edc618817f076e00fc01e8ca3004605fc1db8611027a00fc5d8817f004602242ef861700da089c1db803f0e6a0f6c38f8c9d196201642f7473587ca0f6c38fc03f19a5185e0a48017012e04a41db8111015a00fc36083db0e3e185c1f28cd28e3f015c02c8cad064637f466446c1807e005c1228251049632dc7968ca88c2f052408880ad004a00bc6b04611826600fc62545ef8496360220bc4170ed910460bf8023022208c620b873a844b08940a4817f004600ec01f8111015a009402283df0bde2da42fd8064844b05fc011809b01121fa4212822504620f7c2084429804a3792208c111015a009401f802f0b5e15642aa80450bda17bc2fd806517462ecc12283d31b122eb2118c17f007e008c01e823107be2e42118c03b007e00f460c80d1022202b40128610844b08c40bf8023022202b4012803f007a08945c883979e0e0192112c23102fe008c08880ad004a01142f685ef0c4e17ec032822507a60e5a112c03f044a0c2418e8e2916e5089604c803d007200641058229044a07ba1cbc111015a009401f803b005e01142f685ef0c2a35ec2fd806516d22eb45cc80d10df21c0c1258ad31b360b447998429072e1b02118c09b0112109420882310bbd10460448411050e177a208c03d17e105fe01c803f00762bd401187350fd62c340a480d1021603dc30c86370c2e2b6459b80b5082e05fc09e841115a1105e2458416882302d401c803f00762bd40a480d1021603dc30e86631a1e00f458e8089005e177c109841116462b54113841508262c9c38f82450109104605a8039007e00ec57a814901a2042c07b86190c6e185c6ce803d163a025c00b80570496065434e81f908220c240bf812902662c0256cc039007e2c34570802915b12b862fd8039007e019456cc3df15a12b5604485df042600f401f8039163a089c5938245016609d2032c13d00c92b4e02b81950bb1019605480648e6b008c01c803f0e6a2caa3f2c70f0b3d1cd62168039007e00ec57a8097011211440788735166e2b4c3f28b0c95a7042c245873a8e6b10b401f803908a203c4236803b15ea1fac586810b0e7611bc39a83d308b9207616986f08e8717b402247218e1e16920ccc2cd1b0d008e01c8721033200ec011843515a60ed45e24023903a06643908ad5076a2b541f9809b011200f401d8bfb17ce2f141e983df084a055c5fc8b5b00b20e4c01180a715b20e9479c874295b3029c02c803d17ce026401780190d36365c35585fb1b320f0c376824b09d6084c1068bec95ab00e41f98097007a00ec017801715c62b4c56c83d315c20e4c57384b30e0a1a6c35583c108a6115c0958ad4903b1c841d983b100722b9a390c03f00721c845fa881d15bd3ec60c881c29f5f07dc6714fad807e00ec2b9844c8e43066423683d308ba0f7c3904bbf8b261132390c03f00762efc01c8adf19121fac390810f17b13ea605782450d9a1a742f6800300893e860ca8d6a97fb3d3c2554bef8496366a5dcc5371d25209e2c08da31a8113b62ca8fa08333066401f803915be13b45fa881d876e2fda390c03f17962f643908b5289db13b40cc803f013602245fb80f1104e10942708cd510390666276809b011200f401d819907660ed45fd8be7178a1c7c21283d307be2fe45ad83ed19aa008c053881d096e1d0e5fe855717de09145dc4721826a1c820ccc0f100723ea43a18ae2832f06640cb85e089db00e420b84ed01e23ea45714fab8d3e365c6878d99001203da7d4c09b0112109401c803d15b200fc56f8ae719aa134e25984d297e71d242d284e70e812fc601c81ee906f1aac31f483584a237f2415ccd508491ac62ea8f7689db2fc420b80f10136022401e8835076a2fec5f384250fd20f4c1ef854517f22d6c02c83ed0726008c0538cd517e62ff412984b70d6220dc27685a50e121b44251882a97e700ec5e2803d17ce03c42ab855517de16bc1228bf317732ee43f58bde977300bc5dc81491ac12fce01e8039106e07bc2d281af05821c243d78669057920d620b80f10136022401f8bf517ee109441a8cd509a520d626d84e11069134e41b84e71055133e2698573099d2fc601f8bf1076a2fca7d3c00d0749184609e86109f4b3e9461f813916fd3e9609e813316e51d1630a80f4882f1d3c3a283b7082e00fc01d8fa5021a) (ReplayFast.packedGroup 6 0xefc46481b3092a37dc279822f0dc537de28a8df69b07049446c83d7155e11ac4cc81b30a2a12541df822f0dc638a2557c94b08d62aba117c6d31e3d019e117806691b3049446c8f111e32360c3848e370b4a139c591891e9b071b446c181b31176139c7b64f19923a3e646ae8f189f3314541df87090dc238a424c8f1996462512788c46b024a236478c8f109f13165c2bc4f199e3206cc6c187090b4a38dc2738b2314ed3c6624a897d09ce20e2788c46b0a2a3c4424c8f189e2329d41df8f1109c23c665918aa89e23169438486e11c51360e3688f1e91b314546c188d911a212542e68b231e2216bc46d851b1e3215f436f88d29b0711ac6c189ca9c5313cc6fbc51b1e21360e28a8495137217345918f110b5e273428d8f190afa1b7c4df43d793a611ac470412588be38a41e48517066604940308d8308d61d7c1eb4d838792145c199812500c21fe41ebcd8304fa00841eb82af1bee0c927bdcd351d59178e2f185a09eeb0aa41964f639e423db27a9c46712693a660e98e989e6310d45ac4f2f86a62ba236fc39b09c21b7a795c12508bd1b7e2d1870f0dbe12e278cc5930e820c642e24585853216142f04f118b9a193c759845e93b70a442b349d793ae136c4ed4d53867a354a785c59905dd35560d98d5519cd3c1e2e8858e9c270a447094efd82ee05c4434458f8b1e1bda77dc5890b813bde0d985851b813afe207851b0ac53ad60d98ead85320ada74cc59915c13a262e883f9080a15726fbcdf70ac1392e13582369c6f13647b84e29824e117a713c575164d38461af85950b8937f614385669bef018420282691bed2ba657485c48ff3008c3fc43d786660f5c2ac823a9aab0a646aa4df784fa3bdc0514de58b2615e26eec17702e2226a6e5c59709a931be19b8c6e910322044864db782ee2152174c2f905d136d619b8ede9b4f05dc6cfc33f1e2d366e2e58bf89003008c4004d8980461f8a6c1c127040308040104d479b6a168a69dc5810b4134ae1af8d2a9a63173c2e04d2b8b2a1722694cd391c95349620283d09a03164426a4cf58afa3afc7b14cf385da335e0b180d7025533260648424997335542d24c1f86a6307a65bc4e30aa132be3718ca18e16169264dc4150a9d32562c584ca9913008415885788c0302dc3004c1f8b9e307a63ac39b097131be141823e98c319f467147a380461e8a625c92509c6248a440c17311011d7e011875e989305e44204c2d84c6157a614c1a304be084260fc5c70b8a16443f54bf98b1217120c4c15b03112fd626b8c28883702c420d4bf388823c425f8c15119e9134e20284d28237136408d4bed81623e725d0cba119292f9e01a8f30977f02c47084bb382ae3a625d7c3f51d112eb61288dca957315dc55c43978a260e5a5c8c02b1b4d2dce0a98f88950b13645424b6984b63caa38dc0b50e351c6605987188e2f0fb438b470d849e1c32382c0370e091db60b3876c845b02f411640658052019259bc0af1e5d1c0e1338f0a8ddb00cc38140a7814e1bb2593c32f1a492b562e78ad4958b0a8c562422984c208a2591c5cd1ee92c7627f8d309603172c69d4af984be33ca373c05300ae1e0c3a686e70eed2bde57687d495df12dc3f44aed80aa015c7564ae98aea0c92110c1b304412b8e3cc851310591b9e75581b31d6a1b9a570c2a905d52b661a985c295ab0d547c54ac586620c9255cc327065a0ccc6984a878aee1342540c10f106929fe2a9882b9e321692405cd73008d20261518331064d201610a865c8fd7101413185010a851fa66948f988acb06542b2474188f6117a39dc4e509be13a455c46978656088c693461789ae13942718a868bf32a0c5408a7e8bdf15e42aac49d0041134e2808f34882f068c69543c181ae36e21dec19b03ad0e5e10282368463091c05b854d1a0108b611385de823715f42498f7b0b4101b625b8e36804700ec01c823100da008c08d87eb15d5046e1da803b0fd6303a011c11b007608c40368023045a0ecc1da8397186a00ec04d8089007e00f43f484250b5e15545b58c1b1872133c09e84b70ef50e5e1ef83b5076600ec61a422d804608c401d8039045a2b1409e811b00da026c044841715f21fa42128039007600f4576803f0b5e155457e84cf09661dea116c039046200ec1ef8cd715f1046e3f5803b007208c40368023013200f40178019072e2bb4575822d077a2be41ef83d3158a2bdc014813d07da0e4c03285f90c4e1a5c1e083c308a613ac6448ae901a6051c6c1811b04960c241088aee877b08c466b439780760ecc1da8c35076a00ec3f58c0f00760f7c1da8025015a04441cb8b6a845b026401d80390032015c029805515de2b14574822d063a082a118c23100da008c01e8039077a17bc08686170e761d043f584d316051d06086809b011200e43f5882b16211cee22780f1086a201430b84e509b6202c66a88088c2f00e43f58b148bdf01b42f7844f0c2e03c22f7c3bd046200fc01d873b08a22fcc38886cb091e11b45df43bd8462008c068810b02922b54228874917e610b438780f70d4a343c2f9874109ce0ef401285ee95ab2b5424480f095ab008c085873a8463008c56a810b04612b5603687eb0766307a569c5e30b492b4622984868edb116c0954229862e08a239ac14901661a72399c5cd0b811c7e0fc86511e751b061668eea8c2f)) (q (ReplayFast.packedGroup 6 0x5ec24780b706e50346068842b0871026e2ca87f90136022404b818b0e9e16741838b3e859f19f416c409b8ffe1ff43fc809b012e173c167848705a210442ba8b270af616442d187090dc2118c1df83cd1a2e11ac3ac877b0f0240c43a542d1859e16f43fe80970136121c2d685750132025c00b80190a221464106832502520f6423142cf8af61ffc3fc82cf0b2216542d187090cfa173c3cf876708ba117c20883bf0a2a045416885c7067a0b643eb87b50fb633d43ec85130f2235543e9476788ce11ac3b3479f812e005c713812b0b9e11747bb8515183d12d601187f285b30a6c18842d18136026427d8542859f1fe43ff87fd0f4a16442e787af059e11b423787a908ba117c20883bf0a2a1ecc67a83cd0f610b3e2ca879f0ffe1ff43d2803f007a00ec16782d110023062168c7fd0ffe0b3c2ca879f0f4a15ec2d187070ce60b442b7843105b10b463fe87a50af61ffc2ca879f0b461c1c35e8d2f0e4d0b3e2ca879f0b221ebc3d2857b00762edc25b84b50966167c3848707059e10c416885e0976f16543cf85910f5e00fc01e803b176e16e44008c32976f00fc01d8c2f100303bc39347ff8b1220023c4c7490ff2025c044803b0f1206140b980e3176d104604b801708211ff63fe858d10011ff62cb80230ffe008c08d87fc987311ec2264c37821a042c58a46ff85361782167cc390b7616e46158c37059e10bc37f4cef9dc633bc7b84eff9dfe012282ac5cd1f150b5614f833f05a9414e7fe81af03ea08da572c03f007a00ec2cc8ae50aee0bca757c3331d5d3ac62898eb09f2f098c79f8f96a04f042c8134fd58b9e3f52805c5cd201534962808d24872f0ccc1cb4b9181562e425fcc5cb17f140ae198902a838300d40e04d8580663612748c14b1d213eae0198faaa04f05248134e8f8c8617cc022800503892fb60878bed0766343c37c801100063a3a6a8c0551aa12fe62c485c104d22fe2828c60b0d1614a2827c5910a82170a826d00d0cf1412e19c8ceca09303246de4ec19d821682823c29b1ab3038c6ac4ec38a663b0a822c3c908b9410e1c5904184ba3ca281fc35906ae028a7eac32f1fa913562838af909a940f62d58566a07703f4177503985da076c1794af18222042c5784ca783be0bca584c5770ae60bb2579c4c50af12b962cc84d0843b07dc10e4add95ca2c245798adc991b017402f832a97432e846538b970436323281bc061004140d60b68326a06716ac2af5031893207dc27c502f83ee0c3a816c163020540ae15182c4a053058c06b81008d1314943458688a04f034407b4fcd9f9a2802812c261042127764ee895ca04710d46a849dd935e07dc4ee4b2b87620edc5955021854a0a9c010501f85560ab40104fa9806a3ea280ec59b055a15e280dc0ff1da1406614d829913c92fc60ca8bf087ab0f542d74bfd97fa0ada80bca4113d203bc43d5015892a13ca560c4db1581154e272855298eb147463a500b86c214d42e14fcb86c23f2c192422f845e12927f5c5970bdd3c7e24e8fea9dab402c25246d39daa3c7a246c26f19ca12341b944a98da634d415b856d095138ce0d982991c65404e0778c04a02306e4010500f84d209942674fe789c63f9a806c5cd0a5e2c8c2af8e590ab9402e36a872097a32f442d2471f84861c7a804c1f50a3613d2803c59f17a333bc5e84f998d7a1c1a570c2a91f322b82719c5871c663ab2802c5cb17f23fcc2434f7b83663dea801c6a70dad40061828f609fff124c37f4ffd892a13d279ecf3d1ded3fee7568f4f17a13fe614c8ff783663d7a707ce0f0aa53fd67f7836e933712644cd4ee79a923b9c15c46218cd218827f9c5cb1602102c5fc4239807e08e27f8c3031f3d3fbe2f286929fdb09bc2a84feb839e13427f4c5931f893f9e13785e29d533aa42d04fe5896e3e6a7a2c05b00c2021c04a8f448e63008c3984fe39fae0c927f0c4990a3a13d24d0c5810afe26827efc3270652017c7eb4fdd80ba017c1944fdb881634127ecc08f090d3f5e15782b10041389e7138fc49fab0d4c1c64fd3882a33927e8c26f06dd3f3e12b820c9f9b109c4fc4fcb84c6170a7e4c57f0b0227e27e3c0a1090d2c761928b1d0af13f162e783530b893f0e26884cd1f8310241d44fbf85520d7c1934fbd83ea3eee154835f064929fe137841509d229fa7dbc5910bdd3cbe01082af0bdd3bee2e58efa983f0cbc60f85cf1e5d309667887090ada3092117c56b1da90496092822f139f273c7a9c46b1ea5273e54e8469127d237646e846b139d08be7db822e9f73145c75b422f88be1454117859308a13a2623588f092a311ac4a841259f72049428a8e8907a13ee60928fb788be162428a822e9b0707842674125824a360c7ce4fb58b323ece24e85789f3b3e74550846912853e76233846b1271360e6c181251c513e6620b83249def0cac1938261041938a671488d708d2270a714c46708d623526c1ce29024a145477b84950b9a2c8c75b8f9908ce22f46c189329f3322fc6c1893c9def04947148ef692172424233890a9e330aa47b74ef79262119c49d4e298a2a38a424a81250b9a2c8c7088eb708d211ac4c48a011dee2a6a714c1251c513c462bb83249c5311a46fbc46b15311ac628a86b09b831b4c2544d838afa06cc6e048d994c611ac48a422f8b9a3acc2e24125824a23641eb8aaf1b06) (ReplayFast.packedGroup 6 0x1ce6287852d0b9615743c8855e89bb126428e84dd1d510b0e18083531fe6366c580832f0b9e410c7ea426d893614dc283413b84da228c4a6873f1142226c2c884ad0ffe227c24d85370e72217c161887f027616ac19c85c3060e0b6c3e942c3913e14dc256889b0e7e22844a6826d11460b0c24d850703ea1ce442f841110ee138c2c885cf05f20bfc2e18869067a34a43fa413b8ffe227c29b84ad11361cfc450894d04da228c161849b0a0e07d439c885f082221dc271813b05ee2b6c4368c610d1d04ee44d873f114209b445184e310d21f8c3ff889f0a6e12b444d873f1142253413688a30586126c28381f50e72217c2088877053619a433e8dc7062604ec4274adb85ee06ec4368adb0b0236fa39cc4e30e721cf4400886905ee0bfc436887f0b0209bc2d0870f0e26179434a817f19ca15441b7814b016a0fac1a1905095b70cfc671836f03ea392a3ffc89b0e7e228413687ff11451f8e38485a48ceb12547bc426d8e7e228444d8aeb04d909c60b6848684db253418188690b96163c43682990586226c1368271113e3fdc75b885e84e309b44a6830310d2400443f873f1142226c24d853708221f4c42f81db03be09bc0d98c9884db40042e5858f0b2209b444f849b0a6e1f8c3e985c303a23972136c877129a0c0c434900110fe172c2c7886d0e7e228444d859104da146c2e185c102da0da405082651c92133a136c2991ff606c424a833f095a1cf4227888d11223de42c386750d1e1bcc16b82d506de153c079826d04e2104c6b5494d929a2b6a59fc4651d161132577c43d1a1525362c8894d113e126c59f886915de21b4150857895df2cfc43482c3129a227c29b849b0a0e226c39f88a109c62bbc2c081f50b421c24329867d19c621dc1028d0d10be06bc66f4b3f929a227c29b849b0586141c0fa889b0e7e22842718591167e21b43fa829910021c2442f867d040a21dc1878ce3067a397c43f4b3f929a227c593c1d315f714dc24d8afa963f16047b14afb8b221332578c5cf066e0d547534aef90fe173c767494d91361cfc45087ff89c620f2161c51910be144444f85ad0b521cfc450889b0b222534577886915e2228c27187ff035e39bc68682c310da21dc14b858103ee167c384867d0dc20c3c43e8ffc95e325347cf4aef929a146442f889b03661ffc56dcf9f1145253644d873f1142146442f8511113e25344348adb1fee2bae272888c95b7146428885ad0b52164414b829b053221dc4368fbb1f9627b679f820c929b253418188a2929b226c28c885f0b521cfc450859109c6169438787130bca1a5417f887f04de32dc1b7887d8a363d62400c1b30b451ffe44d873f1142138c2888bd1113d1ff629b84ca8e7f14543fc873f20991fd669d886c8fe7102c82047e38a6e3bea3edc593090a17123ecc40b08063a4a3ebc16720691f4e2c8853709991f2e2e1851b19351ef626f8c748e6302bc2a687308ecf1d9c6ef47919df6396458047898a26081419483250aee036c3b6850a827b04f43c487908bf718fc2fd8b908f730bdc73747b58a563a4a09ec13d0f211ece12881c88f6312cc34647af8a0208323d4c3f515dd1e962a1840b0b891afe13182108cef0fec1d745eb99c60cfc2f5443b8cee1afc16b856f08751e8e17c83888f3f2d4c5ec813517951e465bd813316e11e2609c8c3c8f03009c023477b9e7e34b23b3cde104e51d6614f83108ea7059c094474f82d6041a073c0e715e22b6a3a5c05700aa2dba325c193042a192a3a4c10b169d1cc612182768e5f24f44298179121d1cae48f84e512991ca606b902c8e4f03040c546ed820e1b2e045804e8d7b10041d7468d9d420e84311c00d0c27004c6b5460d8c1a05e40bb884a8c1b21f40b989068bb30fdc29445bd82d2041a2d1c5a3045f15a411745a3984a1682276c331059112d62888ede89130cd4244448f85ea353a244c2f51cdd11c624a86d50dca414c252443988f61172064c15b00ba03246c5442b816e380a1cec0311bdd0e564f6846713dd0b46062803902da3852167c3ed07260e7a0cbc20f041606ac282417b82ae3912032c0651d2e1bb2073c111021e2eea072c52d0abd026e167868e805f14b42834023896a00bc22887a30e6203bc2e5809b01e211b42e2833d0ff211bc2c3802305320b5c33a86770cfa1a443fa845f022a0b643e58fc51a921f8a06fc5171a2d03460578048805f00bc23680f108a100be011802f1e961ee2017c0d10ff212246c480d10112025c0c58731007e00e40bd80d10112025c0c5803f00763024217843300722bac60287f90e621e8c0738471004600bc1688d490d221a3431181970226039406f8395009217b46bd81c3038e01e41ce8efe872b00ec0cb803915d600fc604802f00e601bc05781c3180618fc0f285d917fe0e5415a85e085a300e401d8089012e062c575803f1812008c19e82511b360b443f480af1a8e1e22168c4b3181d05ee21a8b1f1619039e01f803d0076300421a8c5681a3008c3fc8097011200ec01c80f105a21d2439387290afe33a47a584ed0e121c1c0c5872f0e5619a435e817b1ab6370c23580d1005a039c30686130c2a17cc0238b130dda2bea168c7f908d61d4c04b80891e96062c168441189363ac2168c03b0f7a0b445ee810f17850b4608681111819026e04d87fe82f71c4c34a87110d96)))) (q (q (ReplayFast.packedGroup 6 0x35c61718b50898b015c2638b53006e2d6c052808f0116023404384c5158603140608fa116ae2d145a683e70a9a090c10a8d63029a3b8c5ac44c5898e2d4c5ad84ad014a009c1da80491d3e17b42fa8b55098a198c5a68243042a09d42a68bbf87a62d5a262c0cb16ae13141f383eb16a6131c5ae44c5818e2d140658b57014a022c01384ad00ae35c45a98bbf085a3bc4126824f16a22d7425f84c520822d04828c435208716fc5ac504185c604247fdc0d90af13bc60188d810d9a2d040a3814b16862d441718ef09ae3031c5a280a5011e00c402b84c716ba093c6c086cd1682053466fcffb07511e066b88048888f030c5618027018e2d140658b57014a02340a4810f20822d243c083e507ce111c5aa8b5303ae1af4166842d008a35cc66f4781814a030c56180cb16ae031c5a290411692043c0a48027011e02343c08b532086075c16680450bda185407c904d885a0eba3c0c0c7168a030c561810f0292015c01880cb16ae02941d98bed086a1e045ac85ed0be21b347a4824f1a5e2d42821c0a501862b0c0658b57018e2d148208b49034a069c0478c15075d111e1f283e707d22d545a98b59088e1af2820c057021e05241258d81106a0fa41f58b511a5e2d6281ac10f206304045a04deb848608543b38deb03f13a9e21684351d4d3a360ab8153029a2d045a18e8d168940b634c8de119d633845a984ad074640561da8b5a9ff711245ac4fdf87d62d5a7eac5131a2d0b86191816d04c230a457c851305c2345c1b442e1880e0b841728579098210f41d74e679cce2d3a7e5cb4f03b62d1a7e2c4eb04211ae635c8b469e733ce47d9c3d316a93e9600781c49f4300e406180a29eb30c240944f4980ae09346cc4d8b80ea02041f383e507d20fac5a98b5516b22d7403086bd0fe6362c5a64e09848a092c5a68e0916953cc601e8ddf168e3bfe0cd80209def2d3c16f8b409dc705140a4814716822d0c21f80d702053b5e1d88b5a9da712cc5ad4eb181823c4c5618e45004e39e2754c0271d3d3a9e0848b409d2f341c79842d187e60b445ac4e798162012273ac24716a139be5a68e5f83d22d3a20fc0b70a9a107a725c4b3038939262158b5a9c8b0ecc713c18d158538962e68fb89c2b085413a4e0d85be2d3a356c3930e2e1ab46cb8ef3076a380e67c8ac29bdf056c5a24de185b62d3a6e6c0350c1635ac3598013078d36fe02b8fa09b672d2c7758b428d771ba435d4d1f802601b2374c0b704a60ecc3d44523842a1ba2168c3ed07ce2d545ab806105a1107603884b117de191c345852309de10745aa45238a9212c41228520841f152425882451b46015c02a800b16962d0c68f81c5064609841098647041e1a2c27585229b47091401a8d6b0c121c746b1818f032a1b1c5a382131696148c1148ee91a5a13ac18f8ef6996f12c46d18cb6883b0f4c20e46bb95861ae60f38b4e883b02045ab842b16a6107435c86bb16a11ae60ac815116b2116c5a1441d880215241e884eb083a394c36386b88d772d5c2158b53096202040a282451b662d0c0a7815316822d642248107059a072435d86469b67116c5ac815716820f045a74da38002002c73c4d8b895a0584203803f098e2d245ad82450ee2150474d80a316ae030456183b71ade36265778b549adf01641f28e00975f05545a084490e51199669d8b4e885712bc1d883e70cca0e846cb842a8ccb0ec41f3866508571adc21546658026001c2a58249016e199413a8213095e0ec41f385f10c8201240e28ac3169207745a382151696105c2758baf0d521ad4215466587620f9c35d86649a932d3412480b707661ea45a48d491aab076c5a74d49969a0ecc1f380b7168e009c02485f70d771aec2154d3b9a762d1471280d7168605445a88d4786f6061a69dc14720522d0a697c5bf16b934a60368b52979317340518ec31cee0ff42b14ae18b2a17341af83310b8614b4570413d827a2f2260ac4410af1111e2238d5e96cb02b46d94b6196c2086410a8b6496c32d8410b8c149a0b112c2bc4cf5898e3c9a674c5cd0fb5337e08780f8996f094c7004c9b902608f2646c14f1a1e35fc31c80f71cea047263ac16501b9004634e8fab00220e7a5e0cc0f1782317a39cc0db025103c66bb852d0e723bec23680f098c307dc61ec26f0bd530ce6738d3919c52f8e02d805f1e911fde5f18f430fed2f8e23387fa902700745f14779902611a43bc4c2f80b6017c6ec4be3850e06f258cc219042e2f8a58bc32f19191436030805f0a19132e2ba8577099516162138584959f02540488f43089e121a3cfcfa50f3d2b2e58b8b19159608545674b19842e086458c4a878aea2a1a612c5d51d9d307e02f805d06be3dd260cc59903a613442bb82ea981b017c02e83311da52c863828e0d16e52c5e5668b1704362c823fec59109361ff2604c51507c1301628b8ed697ff16447d94bdd88c61d4c22e420180d60ccc28c820104792f665e88a3108d623e25e8c46908ce23ea485c90b08d611a45294bcb8042049c7ef4bc3867206ec11b429d88f637ea070c29d01c20ae2053cdcd014d27061df9014936f270420a89b69777101422e4bb788b634120e3c191038d2dee2c08da31d592dbe6b784a295d7064456dc245038925360ce903690ff160476047ff890639da3fac5350abd1f8e2cc82f28fa70a6c39fc1f70625) (q (ReplayFast.packedGroup 6 0x2d141f380b517da01ca313c2311da62d22214c04b16ae025c5a283e7016a08c45a482511da6072a04bc04b16ae0f9c1188b49031a056c0b0815f15862d0c5ac8b51016210d438a40739cbe2b0a025ce0316b608c45a48097015a2d140ae815b02be2d045a18b5105a601cc6be8bad0c3a343c0028d6d0be6012c25687b280e7025c0578b4d013e022c039865d16b9025e31382311692051404b8b5309660ed4346825116a2165c2148d730099025e1188b49049e2d64313814507a62d5402c809700e62d742cb8b5117ce190433b8b4108863f0233bc25105a6361c0e184ad001e37fc793459782be05a45a2810f1681025e1e98b5500b208c45a4824f16b2189c0a2809f012e02443a18b5d0cee377c0228b47000a0ea467e8597095a12f42bc8d6b1f363f5c1258b4d1e4a2d2a33bc231169200d40a2809f011617b47998245169a19762ab84248c8b3cfc108462780ea093c5ac83ef1f65093e1188b49028a05ac0b681611682093c5a8460f84220f441848e60849f2a045a24231828a093c1188b45031a056c0b0815f15862d0c5ac8b5100e601545ae8b4f03be076c5ad8b4d168e02bc12380270c1e2d5c313839d07e60fbc5a98b55098e3bb2313c3b516a6131c67e460f876e39aa118d073049e05140878073015a2d045ae8b4f02d2058c0b581db03be2d445a18b5916b62d1c5a6824700aa009c307823116ae189c5a983b507e60e72313c4c7088619da118c031076e0fa4118460f849e043c5a08b4f03be2d340b48b51048e05ac5ac80ad013e022c2458b570c1e394c38c460f8062051432d8f331f65093e83a824f08e702cc05783439c4e2d12127d07b028a02745a781e303b62b0c5ad8b47006241c465b85f516b2198c2398b51048e3ccc5aa824f168205745a2836d100a19748348b4b04262d740d187ae849f2d3c0f1847316a2091c56190710bea198c5ad8cb716b217c40188def03b62d1c83d86270c2a093c3228b5d168a056c1a18f0104e6183c10a8b5319d62d2a239d07b0c2a37bc0a2816902ca10a45a08f0116a6093c07b8b5d1d2e1c0a1a1c14502ba056c0af8d7d16822d0c7808b5106860cfc07b8055023e11cc6cc4429828a05a40b2816d16823c042148b58a0f717b48389072a0d30924834507196b641d46f7809f013a02bc0268ddf076a2d1c5a983bd098e0ea45ae8443049e2d026f7cd551bdd012e022804b01620ed45ab8cfd16a537be5a38def20e935f60ae815b168235f45a14defa0b62b0c01382cd015e01142f6861520e22d3c16f8b5b1682375c3228def168541c60af816902ca2d148388b40a0d737845a84e6b87d20e7265bc16b02da05845a08645168901ce83c8b5b028a027c04580731692094c2588cb71682043c5a2815b02be2d0c5a8805505a607246c3864701621a2c5ab85271ca715142124cb784a605140ae8b45015a39ac65b4073806201040a2824f00e6394c5a08b5102c605745a18b4500aa02b43668b4f0cb641aa83cc3f507ee0fc45a98d899b122d62735c3b5076e2d4c7358b56a0cf10d41d1424fa0ce057c5a2824f021e41ce82d8ac2a0cf416c561906700aa2d0c0ad8b45021e41ca833cac316a209540a29067021e2d3c5a281df03b605845a68b5b168e2d640578549004e0fdc7c2839d0d8e0ed41db852716a62d5c83bc4ad19f9419e5618b5104aa41cc5a2815b02c22d0c5ac83f720ee009c5a381d920ce02bc5a6507782c22d641fb8255006605146b080af20eb41b45a650738c8a2d6a127d05b02da2d641fb81651686015404f8ac3015a01cc1274645a0da1912838cd95168519168388b5d15862d440a2809d169a091c3b382cd0c891d9e5618b5106da091c0568d55168e009c3b38213042a2d2c0d18ceb19c208345a984ad0a023a7c5aa5071958602b45a8906d169a152438c865f1aaa17c4837cddf168d41b60ef8b4e8c8b02b41b68645069941ae0ef8b4d06da41a62a48276a0cf01540a28f69a0ba376a729c09f02be05a40b2816d168a2d045a18b59015a043c02a824fa046394c5a94073813e022c04b8ac300e6093c12a824916962d445a68f6902d205940b68b4516823c045ac810f03b22d1c01380450bda185437c860f20cb10b41d48b529ca735446fcc42d07511d0e0188253096235ac36680050e85107601f877101463c14120826504b62d2c5a48b4d00ae06546fc81c5015e3e6c323841d0d160edc7298b5720c713bc7d9506184a60f8c2934e9783462d2c0cd8b47003a006483084c7098a3a5c5a95061885a3c9c8288b52888f093c5ae8243169a1314223505f876a020c0398241007a1dc41c9905f095a33840eb83bd1696007c5a38243004e2d3402485ed0d320e7c2169061168210d42238d0716b141860b48108a0bf01cc74f905d804e3f2a724c24704aa2d345ae80cb07fe38122adc0c70ab507860f08e491699416e0f18b4e9bf31dc425984b116a637e45ae4d1d861a047a05bcb5d0a960fac05b84ad0482028421682f1168200cc0aa81cb1692097c5a58f3b0d8e149a0e5c15500660b4c4018d991b62190400781ca9007002400588028d77152c05b824104ca09845a48b4b0d762d1c5f78d1d1c29416602b81951f35415e120825904b62d245a8819505a603560e5861b01a918062a58600a0a72d741fa83f716a6410621e8b589de305240a58ee39682) (ReplayFast.packedGroup 6 0x9345a4803500aa036403e80850c262d642ec83e707ca2d4c5aa84491cfe1af22ecc0d902ea035c5a1815100aa01f41268b49006a0664042801b002e012c1f180a30c262d643308643067a007c5ab8f131c2e2d145a6836d04ee15142ec8b5307da2d5437584ad17de2d2c280869a8dd7150c27ec4fd0d5f16e42bc461387e62d4c2ecce7f1c69066600b801b0096029405880a307fe2d5a0bac0d71686054419e824d1692036403e80cf002e006c00f804b16ba066405280b101462d5c1fd83fd07f22d4c5ac8b55096e115c0ba86eb0d5e176438b847789d61a6c5a5417581622d5c1fe8b5907f22d5422b80751afe1b1408e847702ea344c5a2419996ba035c5a18151049a2d2401a805500fa1ecc4058d991b2e0664216844316a612dc30983a48333035c5a1805500fa05441268b49006a202c30486c703322d643d784b116b51ebe03e85d909d61eba0ccc80b1cda2d4c3a7824d169212dc06b8b4300aa01f40a881989017036406b83f707ea0fc45ac8b5316aa348c35e47b38b221eca3d7c0d71686054419e824d1692036403e801f0f5d1ece2568b5d01ae2d0c0a8833d049a2d2406c807d003e15e424d87af8d362d2c6df86ad81b2035c1fb83eb07ea2d645ab8b531a4633da34dc2111f2a0832126ce0d049917761fa81e115860ecc2ee84c9895e2d6a126c0d9003e075c1268b5305cf13042648578849b036400f81d7062e2d7425680d7168601f4173905b158609341fa80cf003e02c45ab83f907fa2d545ac8b5b0726115c1da83a10d5a1a6c5a586290d562dcc332c3c70c630c247e2424da0b6093456142e781b2007c0eb831716ba005c00d804b01460b9c56181e1018a2d5a173c01b002e012c05180a501b2007c0eb80d7168601f4126c31716ba0fd4256805516b60ed433285dc80fb090412682e716ba007c03e86310a6e075a34fcb571e2603145a28ac3021e0ed4026463180fa41b45a6824720d5189e5a981d703b212b46c18b4715863aa45ad42e785ce01f2262c0170036031470c43c18a223a4a126c07d049a2d74173c24920e90b8e17180fa849b01f412080cf003e0f041ff8409081610145ab8b5316b22d5426281d7059a3b5c1268b41086a05ec171cd11059d093600f807d048213140eb80d705ce0b8c5a88f970499131629f83c180fa090400b801b003e012c05183c104222d2c1218b4d0c4e13147e546278522150a1e0c01b0482005c02580a300fa007c7eb831703ae150c148835f1cea2d3218bc4bf15e50a267ca8417065901f612080170036007c0258b4904a60944122824b16ba2d445a68b4b088a2d5c03e8b691f422d1456182891fae0c8c18b83c1041a1a5c13e8b470b7e150c0138b590916020c73f8b530766106a1e0cb4904a22d441298b5d20862d241258b4b04a62d742808b5509d609445a8828906462d0c1848083019e115c5b986310d660f12144cb49048a2d34025801b048201f41288b51002e028c1258b4b04a62d7400f82111a5a0a241b482ad078101f65a4825316ba10145aa840916a60e4c2058b59002e11145ab824b169609145a6825116a2020c03f807d00f20904067801f0a760834108822306120c8c5a38b430322115c5b9862b0c62176c364802708ee2b0c2458626888b094c5ae804b07fe38221e0c5bb09fe15e21a6c3e908da012c1e082dd1b722d0c08380d9085a110c2228b530af20ecc1a68b5508ae0b3c34f87438d8a11e21a6c3c1069a2d3435a8b5d04a6077c5a446b5880a134e27e8f34869b09241218b5d09a62d2a16dc1591a760b745a841cf8962094c0e286470d16418200cc01f009640c42568019039e2d2200cc2db0162063c00e80190096094c1a6805700b22d2c5aa8257033a10045a38fa101462b0c0638b45038a043c6bd85ed1bbd0d3612983eb0162063c6b542db803a00640ab814902aa2d645a28b51080e2da206ac253086a12dc06a4041968a052416680a5010e2d340258041021e03345a782db16a239241b6834d0d0a17c40ed906e8d1b033c0948f00849b09345a5400982aa00cc05885ed00121b34128824720ea2d2233bc4ad098e1bbc5a94597804e11d60ec8b46885306345a28409068612b467d4343848a02cc0a48191038a190c6b686c51c9e2d641f48f85091636fc02c8b4b16aa14046858d21085a114c23a424f84ba36f2118c057042a358a0b1cfab073d05162df8b5080e735b42b2404b885201cc0258b57012f0edc5ad407380962d5c04b83e516aa0fa45ac807315de2d4a04bc42906862d140258b57016208c45a4809700aa00040048b4302c605945a08b51021e202c743409786862d140258b570162025c1188b49028a093c7008b5904a22d440b481650b2e2d045a18f01009a17cc09b8c8c8687012c5ab80b1012e08c45a48145031a056c0af8ac316862d4402a82511c0102c605880b50685189e0c68b44812f12b40398b53013e33ea039c04b16ae01cc5a0815d168a02d41f38163168601540a28231169200d40b48b5104a21b3435a816b16b2122c3658de3158501ce0258b5707ce08c45a48145012e2d1405a8073086a2d640b6816716a22d0c780825105a601546c2810f08531b2c561407380962d5c04b8b45016a0f9c1188b49006a05142148b5102ca2d0c02a862700e636646cb8ed7074501ce1188b49048a2d340258b57012e))) (q (q (ReplayFast.packedGroup 6 0x2140a3816f16ba0974134826304ce2d345a88b4b169211cc186803504ee07745a9861316b219845aa8b7307de35e20eec08502de2d741338b4903ba098c5a5819500fa3b4c0e241dd810a05bc5ae8267169200d406b8b4304d22d441318b4b061a065412e8b4d08e6051c050805500fa033c31f86411b3a18a46cc81fd023e0fb427581dc84ef02140b78b5d04ce2d241318b4b032a09745a6847304d22d4405080d71686036403e84ad1cfe2d4c27f838f038905be042816f169a095c12c8b4b169209dc31f82f1095a2fba178c2770c7e02140b78b4d04b22d2412b8b4b032a34a4042816f169a035c12d80d90a3602841d78d231d4509de06b8b43010a05bc5a6825b16a2095c5a5830d04b22d240ca8147014201f40678d9d0c5207f408f84eb09de077622983d116a905be0ee8b5302de2d2404280a103a2110c1d741dd82de2d240ee8ac30062035c5a1808504ca2d442398147011a015403e804b07ea1824331827706d60db40c18b4484ef11cc8348b5a83bb035c5a1808502de2d241328b5104be2d2c1868b51031a2d141b684730c9607745a3416f88e605bc5ac83f704ed0a0623984b70e3a1ae213bc147006a035c5a1805500fa36646cb86091ada012c13b8b53096e01b46c38013059a0e94216810684ef021405082f082df05bc1fa8e8516a505be239814701ae2d0c02a807d010a0284025816f16a612dc6c382cd1c7d09361078b5a828f0214050808d01ae2d0c03e8017003601c40408153028e05445ac8b4516a2341c0c6826516ba2b0c5a4817516a640543d44175809602be20e8b5a810b035c5a180af04ee2d4c042815319bd05be22483a8810b006c00b804b015e028c0428b451e2605bc5ae855b169a152c1f580a502ea2d441268b4901ae2d0c02a83c31b4502160b78b5d0d5a035c5a1814707860a045aa816f16ba006c00b804b015e028c052824d169200d402a807d019e007c04286091afe1b1c6df8529169613ac30743c384ee2d4c1408b55095a110c35e427785022d540b78b5d0036005c02580af014602940ba8b51049a2d2401a80d71686015403e84b707ea0f0c5a281470c1209dc3638f3509d614a2140c16f16ba006c00b804b015e028c052817516a209345a4803501ae2d0c02a807d019e007c1f8828116a612dc1e18b45028e021430482771b7e35fc3638b5916962dcc3188528878702940c68f1305bb39143d48ac2850302bc1d4816f16ba0fc400d8017009602bc05180a5049a2d2401a80d71686015406c807d085a348c5ac815308ae1d0c042427780aa361c1668e4082df006c00b804b015e028c052817516a209345a4803501ae2d0c02a80d900fa033c00f85bb0b7e15e45ac815309a62d541f78f3308ae0214304860b0cb635fc3628d6d0d662dcc23c8309085a05bc1088b4b1b7e359c25682cd0a860da42a2836b050209dc5a6416f89d6126c1e38f2707262d4a057c24d169202bc16e8b4b07c600d406b8b4300aa01f40b78b53080e10042048b5916aa2d740a9845709de182c359845482df05bc5ab824d169202bc16e8b4b07c600d406b8b4300aa01f41e18b5d081610145ac8b5502a6115c30143c3832a0f8c06b8b4300fa01b425b86471b7e1a8c0a9847716b20e4c2018b5482df02bc16e8b4b07c6023c0ba8b51049a2d2406b8b4300fa006c1fd8e2b07fa2d4c5ae8b59096e054c6df40af82ea2d4412680d7009602c40cc8b5707fa0fe4232816f158602bc0568b4d168a0df46d4416f968602c45ab83f916aa0ff45ac845707f62d74267818d168a2d240588b5707f62d4c25b893302de225a16ec17516a20f0c5a782dd1a750f0e1f1824d169200d406b8b4300aa01f404286091b32182c6bf8d6d1b2e1acc2258b5d078610041fc8b5316ae12dc68f8477811e1bbc23b43c381ae2d0c02a807d07c609345a48035010a35fc30586b308962d746cc8d97011e033c00f8b55078608441848b7316b2101c1fe8b5316ae12dc6f88477809e2b0a1e1cb5507c6015403e80350c161acc275845508ae2d642038b5307260f0a22ac3e30789112e1f180cf003e1024205840516a62d645aa845716e60e4c3324175849a2d2401a80d71686015406c807d019e007c19e815102ea06642ec8d7f08960f8c204840b080a182c5a98b5916aa1acc22b8b7307260c3423b83c6889717646bf81750332035c5a18151067a09345a4805501b201f400f844b095a39fc5a984ff16961a6c22a84eb0a022d645aa83f308ae373227fc15100fa033c0ca830d1b7e2fbc08f83ed0c7e114c5aa8d9d07a213ac0fe44558d3613fc357444b8036005c02580a30bb235fc0ba819901ae2d0c0a8833d049a2d2406c80cf003e190c225845516aa1bac34d8d091696114c68e445582ea112c0cc80d7168605441268b4901b2006c00b804b0146190c2ec8d7f067a033c00f85b90d362d2c1868455023d16e601a84eb0b7215e427f86b4889705d40cc80d71686015403e8151049a2d2401a80d90036005c02580a30c86182c35985d91afe0cf4067801f16b21ebc5aa845716e60c345a5869b09fe13ac2bc83c707262d4c2258f268f5f2d0c79a86eb806a13ac28086b597e22d2a321c64316b20fcc1f78b5316aa198679386b51a09190e3098b5307ce2d5c32183ed16a9190e21186ea8c27112479345d982ea066406b8b4302a2) (ReplayFast.packedGroup 6 0xa045a8834907c60f9c16880a31e262b0c3788b4486932d341408b5108e603545ae80851682053c02a804716a601f406790511b610a060b7847301aa2d7407b8b49010a2d040a78055008e2d4c019807d003e012c1408dcf0e2a10741a486290d5610b421a8b4b06122d64225821109d614045aa839315a20f1a140c04716a602145a080170036012c1f183e701462d5c0628f13158620745a2416f88e603545ae80f7169202145a0814f008e2d4c03e80cf014209a41318b5116960b4c186816f083a047c1f6845316aa14f41e840d581ee2d240428b41029e011c5a9807d096e0fd414080d5169a11cc26582d30a522d4206ac2810142011c5a980f7169212dc0428b41029e033c025825704b62d2c5a8819520ae0c3416980d5085a1c345ac863f0c522b4408f4281808e2d4c07b8b49096e02145a080cf002e006c02583c305020294058847303a2028c5ab8b4d05a60ff41fc8b51169e2d645aa83791c762c82140c04716a60fd407b8b49096e02145a0814f00aa00cc03e86090c1635b435184cb09fe2d34140806d1586004c00283a501de358227fc085168203dc5a48b4f008e2d4c1fa814f00fa015401986091ada12dc0f28f91168d132e0238b5307ea02145a0814f00fa015407b8b49096e361a1e1c04716a60fd407b8b49096e02145a0814f00aa01f41668d8703a3011c5a980851682033c00b801b0096029405880a316ae0ff41fc8b5917662d5207bc04716a602145a080cf002e006c00f804b01ee074405280b108e62d5c5a682591c0a093c70b81d707f22d745ac82cd16aa2d6c2578bb283a303dc0e880851682053c02a804716a601f41e18b5d169e078c5ad8ac3095e379a261c3fd090d0f0e042811501ee007c13381d7055a03720e8c04716a602145a080170036007c02583e307ea0fcc1f38b5d16b22d5c13390491c2e075c05180c500822b0a07bc115010a011c07b84c316ae04540e88265078602145a0814f00aa011c5a9803300fa005c00d804b07fe2d6c051869f0bda1b34262c3f32085130e08a81d104ca0f0c25680851682053c02a804716a600cc03e83e70bba182c5ae86a316b60ec423bd06720850f0e0238085033203da0e8c1d116b50d260428b4100aa053c03e80330c1218bc74883c3069110760428b4100aa053c03e80330c1218bc1868e2f1d220f0e1b581871689074608a804716a602145a080170036012c07b8267033207441f183e701462d5c789869f019603145a285ed169a2b0c30a8d95021e0b343b341d1810a011c08a80f704ce066425680851682053c02a804716a601f45a781e31bce2b0a07bc4cb01b9011e0428b41006601f420e84ad01ee011c5a484c716ba2d6c1e18b4300aa053c0e886090d8e41b45a685490a4d074620e80471692074400b801b0096029405880a307f62d5a023c0851682011c126c1571c9e2d62023c01b002e02145a0804705a62d4403e841d095a03dc29482cd00962d3c1268b4d06f20da47eb870116ae02c46df8b4b1dd60372126c0851682011c5a782d316a21314561841d095a01f40678473049a1024261837b168a043c7478d0f08ed130e20e824d097a130c03e80f7095a02145a0804705a62d4429482cd002e006c00f804b09fd093623980f7010a2d0402382d316a209345ae452984b609845a68b4b08e636fa262c047010a2d042dc855b0096107407b8085168206345a281490a5213145ab80b1095a2d3c0f481e7169a2d1c5ad871d041e01545ae8b43098612f43124529895a096c0e88261169a2d245a5847320b103de07b8ac3008e02145a085290b732d44169855ba0b62d22294c0f715860f8c00b801b009614a4051826920a62d7467b8fde8a5303147278b5707d22d6207bc41d008e0b340428b41002e006c00f804b01ee043c83c8b4f168a2d7438184c3097a2d241698b5104d20dec27fcc8906d103de03a808107c610742568085168201f406783a9085a03dc6878e8f1692131c83c8b5c89a70b4c0a244779bf203da232cb511e0a2d2a22ac0851682005c00d804b08a9107620e8cfa88ab39640658b511c0a0b4c5a4444980fa33845a580570739107602382cd010a2d0403e80cf003e028404783e3080e10041fd81d716b22d545ab8b4902ae016405882d316a22d3c20e869d009e1bf4561810f1689107621683ac808f02145a0807d019e011c1f1840708020fec5ac8b5516ae055c02c80b11b6210b41d68047080e2d640428b4107c6055c1fd8b57016201f42008b5500b200cc30486c708122d742568b5b0a8e149a023c41d16ae380c0238b4d083a2d5c1d4842d19f602145a080cf009610f45ac815701f6343c224810f169e2d147898da9084a0e041c38e56889311cc2568085168201f47478b4905ce131c06d8b5d16860fdc6a84047883a2d5c1d480170036012c02380cb049e414a20ec3a9208202c467d84ad075210b40428b4100fa033c0ab83e91b6201544018b4316920f0e06d82e6871f034400281c2815f02bc5ae4047810a2d04067804704b2096c12b8b4916a22d2c1d48cfb085a12b47c182f18c361592023c085168201f406780170036012c05187011f4202940638b5715862d14087814901ea361468780010be6025c0234277a0da2d220eec0c7168a043c6ba416f8c5619040ca814785a6070a042c07d019e035c06c8b4300aa)) (q (ReplayFast.packedGroup 6 0xb920c4c04716a602145a081d1169203245ac80d51686005c00d81c9029205545a28b51031a16fc5618b5d03123a6c5ab86e9169a3ca41be8f8e831302341ab8188839307445a4804716a607245a882d104b609841348b4d16962d7402b81951fc90b46178816f05a22d72178c1d116920bc416681c916a2011c5a98ed303a22d2406a8b43010a2d04019807d003e36fc6b58b4b03220c8c7748eeb168e3c94109836b1aca2d32178c1c916a203245ac82f11a5d07260238b53010a2d040e88b4905a607241788b5d02de3b4c03e81d11b0e2d22178c1d11692011c5a9807d096e361c168c04716a607445a484b70a3603245ac80d51686015c02c84f716962d54201845b07a2140c68041c983a22d240648b5901aa2d0c0238b530142072402b805916962d54131845b07a22d7428184b71a0213da0e4c1d1169202145a0803300fa366432081c916ba098c6b38b4a8393011c5a9807d096e07220e8c0c916b2074412f8b4b04ce2d7402b807d04b22d342398085168200cc1328b5102aa182c35982e51b32186405080cf00960b445a282f10d3a1be43a481e315850bc6216848685cb03545a1804716a6114c22d871716a90b460e8808d019233fc5ac41d181922d6406a8b4301b602145a0807d019e007c0bd82d103a22d7418b816f03ae0b346d881e182aa05120e8c1d103c22b0c0238b5320da3522168c1d101922d640bd80d51686011c5a98085168201f421682d101da0b945ae81e11586043c5a282f116aa01642ee42e5810a2d0416880ed03a2103c0648b5902f603545a180db008e2d4c019807d002e006c00f804b062e05bc20581d70d9a028c2f685bf0b2a40e41768b4703be078c75880cc85a307440648b5902f603545a180db010a2d0403e80cf003e0b44561818d168a05240f08b5d062e05bc0eb82cd1b09078602381e116a50b460238b53010a2d0421681d101922d640bd80d5168601f4067801f05ca0b440a48155168a2d441788b550b7e2d740238b5303a203245ac817b003e2d6c6f0842b0c4e2d32178c403176d0b960648b5901aa2d0c025805916aa100c22d848685a300cc6c2860b1bb60b34351800703ae12b437741d181922d640bd80d51686011c5a98085168200cc03e80170036012c5ab8e9b07fa2d140518149018a2b0c08781d1085a121c229845b1e6e2d520e8c085168201f4067869d00b23eca0bdc0170036012c05280b101460ff45ab40c985a22d24064847320e9032606a8b4308da0d240bd82cd003e0b445a4826503ae036c18b81991696015c5ae84ad010a2d040ab804716a610d4019807d019e005c34e860b0bba1a8c5ab90670e0a0bc45aa874901922d120ccceeb0b9e3dca0bdc2d116920d2413280851682055c0238b53086a03545a180db00fa033c00f817b0c3e1a8c0cc8db100ae01640068b4b16aa0e9419184ad1852075c28182e50af106660238b53033207421a4c2d11692011c5a980170036012c1a483c3014a02c42398b57169a093c12c81d196ba13240e843c396a20f0c0238b53019e02145a0834902f6187c351861905a22d240ab843501aa2d0c06d803300fa007c6d88f49001a2d2c1d2825f095a075c2ca82ec87870d240238b53019e02145a0817b0c3e1a8c1688b4902ae10d403e81df05e22d341cf8473001a36c21a4c2d1169202145a08157008e2d4c21a807d059a41b45a68b4f08e6078c0ed82f115862d1c01380490bee11241ce86a3095a3e9a178c1e316b60ed456142d185a22d141a48b4d008e2d4c1e38b5d096e02145a0807d169e0bc405683c285e3055c21a80f685a30d245a6804716a60f1c5ae84b705e202145a0804b07f20b440e882cd05a6399c5a842f1808e2d4c0428b41019e095c12d8b4b16a20b4c178817a87f30f1c5ae8349169a011c5a980851682033c18483f904b62d441698f871c4205ea1fcc349169a031c0238b53078e2d7425b80851682012c16881d105a62d445a7837903050f1e1a48b4d010a2d040ab804716a610d403e80cf009609740cc816f1b620f1c1698b4516a20df4739416f81aa2d0c00f805700b22d2c0b78b54878f0d245a6825d033202145a08157008e2d4c21a807d019e1a740878749078707a4561434988e60b460428b4102ae011c5a9843500fa0a0676980f682df10142808211024e0f4207bcea10c460e9206ac16f01aa2d7407b8b49010a2d040a78055008e2d4c03e80cf002e006c025825d03320a040518fa1018e032c5618b4516ae043c1f390231b0a134c5ac428181aa2d740428b41029e01540238b53006601f41f1840508160ffc3058b5516b22d5c351828082df03545ae80851682053c02a804716a600cc03e8b4d08e60b4430586a302de101420583ff16aa2d645ab8281872610d476b839e82df2d3423980851682053c03e805500660b4430586c91b9e367407b8b4905022d3c1698b51059a05bc06a8b5d0b7e2d641a48b4b01ee2d240ca804716a602145a0843501aa2d740a7807d009616d423c845308ae2d541e884eb09f607f4184836906ea16ba1a4c04716a602145a080d516ba2d3414080f716920b4c5a885bf16b210d4239814f00fa015401982d10c161b2423c845308ae2d5428083d085a302145a080f716920a041698b5101aa2d7402384c516a50a065a6816f01ee2d240238b53010a2d0400b801b0096) (ReplayFast.packedGroup 6 0x3bc0e1403d82062d02011c02304ce2d74009807d16ae09945a8825f16960904239803515862d6c1db8075007a2d1a03ac0570062009c10a8193009217b42fa86490cc63bd40fc807504e60d0428f86cc80fb008c12f8b4b04ce2d74009847316b615246aa8b4720c6368201ec19b0046024c01e80170041008e01e804b00462d5c6c68b55010a01f45a9408580462d5c01e804b07f6021203ec02316ae00f4025807d16b20ff4042c771014501f60118b57007a2d6c00980351586012c3b880a307fe2d7425782491b2600ee01d8b4e804700f4009826b006a2b0c0258b5b0ee20edc0518023028a2d4c2158b5d02de102c20281d716b22d5416680fb1dee10d417182cf00061a8c2fb8018804700d45618b5b0026005c025807d16a6131c2038401074e2d745ac8b5503a6042401180f680fb12b401a8ac3076e004c2a68473009610ac5ae840b080a14e45ac8b551be21a846cb86630d6e1c6c5a2818b06d61cc413c8b4b0426105a03ac2431c2900ee16d802382ae2d02009c013169900661d98e7880272d6c13b80130ee2012c25884b316ba2d4c12e8238802700d45618019007600f401f8b4100fa2d245a983b5004601d43e382d316a22d3c0f28b470322009c02485ed0d3235ec00981c516ba020c23b4075803200d4561803f16a60ed401e8b4900fa0b3403a8b4703ca2d3a011c0351586006401f8b53076a00f45a4803b00fa2a1c01182cd0b320bbc0f28b4700eb071c013878080472d3c00c8075007e00f454384cf0132012c2df837906d22c8c2dd829509a207941998fad0592008a03ac035158600f45a4803f16a600ec03e8b41002e012c5a88ae504a205540e4883507ce40d45a78b5700ea2d1200cc0b116ba1dc401a804b031200645a484cf02a6381c0518b4b010a096c02b8bef16a21904727907917ce2d6200cc18901622d743b880351586012c702801916a607645a3807d039d006612c8771002e012c3808b570342075400c4189831209da0e7c03515860ed401383e3002e012c74f804916aa17b4201869916b20e8c8338ef71d4d06260588b5d006a2b0c1298153010a33ec5a983f50391054e1298771006a2b0c02580a107c606240e48b530e02101c2008b5716b22d542a383b71ade073c0a98159032a2d0c5a88b4b06463c940c88b4683930ed43f44189806a0212058c771006a2b0c025804704ba2d5c05180b107c61024202840b16a62d545ac8df100b21a846cb8d6d1d3e009c5a381d916922f9c5f78b51169614ec792822906460c7c34b4035806a39ba01cc2cd05a640c201ac03519f22d5a01ac55b16b6005c02580351682062401c8f9316a500e612283e7076212cc20f86b71b2e190472a4035848a11cc5ad818d168a052401a8b5307ce0ec43d84035831a2d140a48245006a2d6c2a684730072066430486630e322d445a7820f03ce2d742148b4683330f941f48d88807301645aa840100aa2d0c02b8b4b00f606345a28149048a11cc3b88039002e2bbc6858eed075610b42568d4b1006072c5a382cd16a20d0c0cc4189831a2d1400b848b1ba22d620bdc14d168905be5ae840516aa102c5ac8ed7072601640c7803701620f8c00b804b037e066c0d18b471696090c10a816f046218246cc871f0a9a19446cb8ef5073e0e842788ea7086610bc21a84bb16820c2c6b8416f81f63a320a2cb4d0a9a11cc204840116ba2d540a2819b03462d1c7868b4a828b10045aa840716b210245ae81d701f641cc07bc3b701ed03ee0ab81591dc503de018805904920f8c300406d80da3bc41668b4d08e6005c0258de116a203ec07b8b4f05be2d04798868d1e8103ee5a88b4b00ba2d0c7ba830d0e5903de03682cd08e6005c1848e950d0a17c4798406d821e3bda009cd7b0d3201b40098ef281ab01645aa40c99e5a2d0a042cac300fb02b45a28473169a02c45ab804b169e01d61c18da880e7144c11f407182622d0a023c0cb049d00ce5a28ac3021e00cc0a28075010200f4020c835169100ce3b8804b0066097470b4033968a2b0c5a6803307c6012c0518047169216fc0208ac30066043c3b38b5a808f20740a2403384ce09a45a4881d16a1005e0238b5301aa2d0c06d801707c60fd41f983ed16ba2d645aa845b09fa0f4200bc0d5168602145a0807d019e005c00d804b01922d640c4807100e62d740b7840b014600cc5ab8f131c3a03145a28b4d1586043c39a403380e203245ac817b031207445a4804716a602145a0807d00662d140a482808067011c5a98e4500e62d740648b59031a2b0c0428b4100fa00cc0c4807102f605bc0f0860480e701c40648b59002e03545a18073169a38745ab804716a607445a484b702f606240428b4100fa03dc0a48b45031a0b72039c04716a607445a484b701922d64038817b031202145a0807d002e006c07b8149168a063474d8ac30dd22d5a038c18903a22d240238b53010a2d0403e807103922d7425b81cb16a2096c1308b4d16961aec5f78b570c8e1a8c79c4071814206240e88b4901922d640238b53010a2d040678071016211cc5ab8b4d08aa097412b80fb16ba2d2c30e84b700e507260c481d1169202145a0807d019e09a41318b51169605541698de8831307445a480c916b2011c5a9804b085a0624058847302f62d5c5a680a108aa097412b848716ba2d2c25b8565106e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2f68d7b03862d3c0078013014a00d45618031021e024c5a286cd06f60012005c001168e00d45618027000e2d0400980a5008a01240878b45012e3c4a000c0130112005c000800b0bda010432386411ada1a8c00c805700b22d2c4a68b54803300d45618013000e2d040878b451e2602940188d991f0a00f45ac8e4f16a60ecc72380188083004c0038b41006a2b0c000810f168a01040638b4d001e02940e281c3095a024c077807116b62d4c1078e3516b901060098089010e005c0c780208017003c01a8ac3000e2d040008b4f021e2d141bd8013014a00c46bd80050d9a024c0a781570386359c5a18b59031e2d2c77482290456390a002c05700aa002c5a58b430d82070a000c00f000e2d0400980a5006a2b0c03a836b000217cc03e8639168a05245b2846b0301000600980a5006a2b0c02280410002001203ec37b169d01d601c8b4d001e001c5a08013006a2b0c01d800502ae05245ac8b451e26010c5a986e91a5d010e003824d168101060098007168205245a28f1302ae2d640528035158601347228098800b00e45a680071682004c052808f006a2b0c01886cd1b3235847d485ed0c820014216804d038a0e6c25683af16a500ee0038b410026029401a8ac300ae015403b8b4b16861b046ba4039801e001c5a08013014a00d456180c7168a05246ba8b4f059a0de4011805700aa36ca011c0071682004c0638b450292032c5ab80a5011e00d456180310d9a35842f68003009a1a741d99064801f001c5a08013014a00d45618b5102aa003c5a680c7168a043c0209075001f004c0528035158600c40038b4116a2055401c8d990c82186436685ed011e008c5a482d3106a361c1c78147007612b4021800f00323e0c8268b52804700d4561905d0046001c5a08b5102aa00d456180310026029401c86cd0bda005c0258d61206a2d1403a8f128073004c044801700ae01645a58b55007225345a3403984d600d40d781ef00262d440118039168a3c4c01a8ac300ae2d2c0068001014a33842568b5b0a9a0edc02485ed0d321aa433b852716b900e601a8ac300aa2d0c0038b4102aa004c05280170096043c1b68ddf0bda04a434183090695008e5a880130112005c0118b490072015c02c8b4b16aa068c81b4075806a2b0c00980a5012e012201fc0f51ae6377a01cc2cd000e2d040aa8013014a00d456180311b32186401c803b800e2d0400980a5006a2b0c018801700962d5c78980cb168a2d346ca8e911eb22d0a01cc0071682055401a8ac3002602940448087002e3bfc5a38027012e0e72011c00716822d440aa8013014a00d45618835059a001c5a08b5102aa004c052808f006a2b0c0878b451e26031c5a6802307522d4c1d980750002002c73880d0804700d45618013000e2d040878b45037e2d440aa80a5002e012c216859b0e2a072c1798b43095a0aa40988023087a3daa011c0351586004c7898007168202945a98ed1076601d422d80d4800f001c13b8013000e031c5a280cb16ae00e421680351586110c21f8b5316b20f9c0a6807104a22d3c1a68b50800f00e401180070bda2d3401f8b49048a00e42168ed3087e00ec5ac4007802e012c0808b4d007e2d2401c842d059a001c21f8b58800f091401a8ac300260fcc038814d168a3c4c7228019071e001c73d864680e3004c0528280807f005c0258e0d020100ee1f986990026029401a8ac300620e8c1d283b3001a3c4c0bd86cc802701f45a98013007e101c01d8b58807f01f45a980351586004c0428b4102aa2d44058804b029e2d0c02e803f02ae2d6468380ae8073005c02581028047110c5a9401381da2d2c02f807116ae01f45a9803f0026012c0118cfb1e0a028c1d48b5104c602da011c07116ae02c403e8b530026008c5a48473081210045ae8b550a96016407b83ad095a00e46d18b5081ef004c0118b49048a11cc01a8ac3006202c403e8b5308022d5402c860b0d1601c45ab840916ba152c6b18213014203b45a5852509d611044f640ed80e22d5c058807d16a6004c0118b49048a00d45618473006236fc79d84ad0d8e3bb471a8b5516ba13bc2a5852480e302c403e8b53007e004c0118b49048a11cc02583fb00e21dc40518263169603b483b8dbe81db01c403e8b53007e0fec0258771014609a45a8815902a22d645d78b4280e301f45a9907700e103ae0a48b4480e303ac5aa8b5d00fa2d4c1fd804b007e03dc0768f05169613bc0118b49032a02c40098245002e2fbc31f8d9d0d5607f418483c508a6046403840f781d62d5402c807d16a60fec058803f0026008c5a4824508e6012c07b8dbf0072119207bc07d20ee2d4a01cc0b10026008c5a4824508e6005c02580391b0d03b65a8815502b2052c5a08b59168a394433c8e2c81d701f45a98eed095a008c03e8b5300262d740758b5101622d2412284731a1610b40e58443168103ae03e8b5307f602c401a8175158502c61f1807d16a600fc025907916ba02c45ac83e907de2d5c5aa8d8d1dda14c421240b180fa02667278b52810b01f45a9801700963e4a03ec07d0109024e1668017009603ac818403d802e012c21680ed007902160118b491da600d45618013048a11cc0e48b5a80fb0fb45aa8bbf0026008c5a48245006a2b0c23983b307ce3b4c3f4407580621b346cc839d0c0a17b43208005009a) (q (ReplayFast.packedGroup 6 0x63e17c80fa83131c2433e875881f7173c07d41818a5e2b520bdc47f1ced05d608a846282df07540d64159853e34fa0abc5951f7e0aa41af8cf282a73c6c2d0415183a60ba20a7c1650259053624984db0971051e1ff865c828b0f342d485090b661172098c48108b90476051847f08b9018e0318b6116c504260778088820709940eb40fb818e171207cc47b103d01965f28c53171a019460b40f7887e1ca207ac3e717d903b621f874e81d7124c2c1857081ab0a6c5fe40d1a07e33a476140cd8a7e1702064c4d90afa3692063c5cf071a0e2c3f985c2817f04a4097816708b9018e0318b611826086c60e40b78a5a2b52058c435074902be2c885c4814b387c2e24099989a2ddc10c8c54812f13d4340830e8127139c2d2408981c6044c3108d40810b14b4041c5930b9a170a03fc9b7137d001e003873b00fe139c2708ab680ff1cec03f8abe81031444417407f8e762b02011c02309ce3c8203ec3cd1cc9004e24f801280eb05b433c40718a260814199823c80db14b42e1404985f20bb2022c33f02e221fa020c5cd04fe1fd201ec57d153600f433c8a9f1532138c2b48838807b00f42c08a01153229cc2738ad514a60cf444a8f7f02e224ba01fc1711efd00f628d803d007e01042a0853f0a5e2a7c54e806d009216a42d585cf14a60114390406d901e160450087f90ad615a41b383550146294c036826b04de262454c806b0096270c7af81af046a07d465784f480db1604500835514a60cf47fa8550809300f401f80410a5e2a7c54e85811402146c2b4804900da154437986e109ea07d45628a3103ee412c4c4406d8af6012c4c4804d04de294a025c33903761ee2024c0410a8200f401f852f153e203c3fc853f0afe2a2c3ed80a3153a146c2b589c30096294c415854f0aa2103c135826f131201ac54c80490a3208d469283e0809715fc54587db0b0228040258720809b0cd4150848905ea37141c5404b901e1fe405185690dca13d40fa8ee5146207dc77c8988809306bc7af40458bca1544135826f131211c454c40438b5a3df2020c57d153500fe2be803f153e14bc54d403f89d229ca01ec57d0a6e2a6a01dc4852035002e0058ba5171a08545cf403992a6038c4ef40358b5216b41c540338196340a018c29b03661f4c0fb822102720aea013c62d0239008e27384aa8033144c102850a802f008424f820900270f34734400f817e177a005c00b1956086464c400b8436085c6494009866a123a003c5f9150a185c544400387960f02000c001001e2d240018b51048e41d2001c00f169241b400382cd001e2d2401a8ac3001600040098b4d019a09240018b5d16a62d6c82f8fb2800f001c5a080351586002c5a2810f0002004c052801700122d34121824700062d2c5a88b5316b60ed40268f2d0bda37b45a14009801e2d2400080071682004c0048b4b088e11d2004c00916a2003c5a48007168200d4561800b168a043c00980a5002e3cb45a185971bad002600980cb16ae003c5a48007168200d4561800b168a043c000808300fe02942cb80450bda00243a2400f969e00041288b5104a62d740098089088a2d5c01a8ac300162d14041800f168e009c5ad83b70b7e2d64245841a801f000412281e51699002e0008013018e2d341238b5104862d2c1248b5d048a2d240418007168200d4561800316a6002c2f690512059002e00980c7169a000c5a98001048a2d247588fca800700041238b5104862d2c1248b5d048a2d246f08cea8003004c044800100322d4c0018f131b160fa48204003800200d40118013019a003c5aa8b4500322d4c0038b411586002c5a480030bda18546bd8d0b1dda10b42568fa50df1003e0038b41006a0fc41f7800e80072d140058b49000e2d0401a8ac3021e008c00980cd000200645a980a5008a000c67e8cf7095a10b47478d0f0df1002e7e58007168200d4561810f00462d340188013014a02340258ddf0bda17d4324866300662d2c402800b16a100ce2fa86630bda1aa40118b4d0062000400c8b53002602946708ceb095a2d745ad854904ea084c20b84eb0a41008e00080130196008c5ab4031800202040038b410026029401a8ac3059a00c45a481dd00020b340188b4900660fa45ac840f00322d4c0098089006a033421e8d8a8067001c5a08013006a2b0c5ab8f1301962d143788b4c80630b3400c8b530102001c5a08013014a00d45618d55168e008c5ab8f1301962d140878ddf007e364403685ed1e02198c30a80f9085a2d6c0188cf516b900c6009802316ae032c5a68f13168a00645a9854907ee1c645ac82e116a1008e00c819916a500660038b41002600d41f383f507e62d5c789800f96ba00cc5ac4005854613b2000c00f0002001c5a080351586043c5a28d47169d00060038b41000203ac00080071682055c5ac800f000a008c0218b5300263c4c01a8ac31a9234ba005c1931bd5000600780011692001400980a5006a3da45614005802e015c02a80c91695000600780071682004c052808d006a2b0c00b804b00022d1c0c8800b0bda19246bd81c3059a2d3c0028039169a37ac5a5801906f62d146c080550191006601a8ac3009600045a3819100260294046800f001617b46bd81c3059a00143248039169a37ac5a581c5000e2d0401d8eeb0382053c5a14005800e2d040008b470322) (ReplayFast.packedGroup 6 0x1dc425940cd8b26120c06644fd8b8a3f6c2e144fb836605fc254869089e328945238a7513e229c44478159867e05e46a28158883f0f3420f42bb85360aea276c9b9100225f226ec0c3009d106e20d8a2a81a3074406844d782e2042226ac3311cad05d61df817489a7173476d43a188d6249213bc3a104ed08a61d0822881f70e8407d44cb8742384a264c3a11fd503461d080d0808f0e8402344c787422f22262c3a1179508061d0820089770e843c841dd8742077225bc3a11fc512ce1d0903e89630e8476144af874240da255c3a12041123e1d0901e89170e847eb448987423eda23ec3a11e5d11e61d085ee88ef0e8478e427d874209f223ac3a11d3511ce1d08e5881470e84051402187420082238c1c514ed11be26c81c5123d119637086dc88c305dc0bf43c781de303a0ffcd431d6904767838ff113de38cc4dc407d874214542e6852d1aee0f3403e83c7032e04c40ff827d1a7a04720cbc5150a5a0f3403e8081032e15cc130c26100d90f1e1d080a1011e027c1e3445b8a5a173434385c10ae6165422f8eeb005d08c62c9823088ab05c4071866a889712f42264449822a1d02223c495088b07dc04b4441a00229da21fce8308c110de28c8d16831f16540c744338a362702217c0bd07c103ae33880ea854b15d42bb82a500da34b4017418194ee06044f7442d84221afc13085c2885714646da44299a16135220fc511177110762358a72831f0e841aa818e883728942718a28882327cc27189f48813292c2718a4c880710f426743fb81ca0fec2ae4401850e03921fdc3a10b2a3e2c72c85c0818f0e842ca80c687f3147476c43f589262dba1f9c5770b7e141a00cc2051e2200621f8c3f106463b221f8c511079a16fc28443ef91a206cc48e401787423b240938016828b144c10281451d6d0fa62bc83e787423a021f1c53708210f3e1d09010878f0f3c08e43c582fe3fbc7f640e58a1e03921e1c5371ee50f0624c87bc87430e843fc43bb89c620021d5c51518490e8e2ce8450874311ac3af439f8926135c25140318d9e1b646d586590ce200c21ceca7d09ca2ad21c7c29f053626921c6c0ed0b7a366a1c5c36719d10346068903f010504e61af806c826b0e2c09c813517b50e2e000813317010e0e614823682c734c41b44011802200340b1437d86660c921bdcc0f18560db461343798b5a16a41af8fbb2012170a0a9c5a10e121b840a9821509e90d362be84dc8697038c563424b87361e7a0f5ca4b124605dc53d41cd839a07aa0fdc195049607ea1a4c513093e080c2834343866608146ec434186723d72196c12b06590c8609380dc861f05941908738861b022c04f842486170d4c19783248247048c23e845e85eb2c6400042f189363052174c0cb084903260d980c885cf015c0298b98818f3d2c1aa82f5018d0b962b383e1017a0b8a072c5cd01c90b8e2ef83e085c31f642434281840606b204dc1150135053626d839b0b0616ac2d686cf0dae1b6c353814d1d7e3372097c12f05010b7e23589cc84b304b466b809f19f61132049c09304b2113c7ce42cf82ce04b2161c33f0cf6092215dc33f1dcd093e2c9820f19f5024e12c8093049e0b0c15d846b1ab611a401e42bb849e024c1618dc70ce21c4c15d82df059e169216fc24f01260b0c6e386710e260aec12c85ad0b4a35743b884e908ce24cc0e289368577096415d82dd88d6119c48c42db927611a454c42bb84b20aea168c93d08d22a6a15dc91b08d229ca127c259067238a2049c2590672024c714412f8b3604bc0968cd7013e059c80d8165049e33ea114d01f0042127c7b74093866e024c12c890a8137026c1b84093857609642d5822905a20b6c23388e9123224c4049859b09ce1c243878f810da2179419e8f6d0f9624d4042893685b70b44114825908ce2132168c46b04530964114889508d2213a114c0e312760ccc19c80e3057623ac48d822902220cdc27385a50e121c3c36886a51eda0eec49f839905a21cbc0e9849b05b6372a168c4e7182108a62d582d1067a3e2c16d893d0afa13846ae87090da2304411442db8a5e14dc4a0893f09d2169438486d11eda24ea168cf7f059f139c49d42c384b20ccc5ec42bb86660aec12c8bd88577096419b890b053e10b419f8ce71e2e17a4384871302160524813867d0d2a18643ac836f0c6e04cc6ea80b31c450a062bb827f81fa037213cc94b09ca254a13bc0dd0aa909ce51d846b120500e601c88b284bf02b43084259866e0ccc11c4249867e1d6211cc5ab08f61d042c985c504720922129cbdf186e303a128c25118d2152464342518a9a151c636424f85ce0bca11cc5ab08f60a743a0823908ba10147458bf31da109360bc817111f509260b280a48343068452f893f02e2227a123c8a1110e05dc42b4241909224140bc891a847311ec3a085930b8a37940b2873884633dac115c43f1d16117a114ca351276272c823889a841f120c78a412f81b604ba0fec57f084e11bc2cf8f99086d07e67ee8d3683c30ccc3c441dd981a0b0a0e2c1c50cf107661f68e9c828f032c0a3406d8b9a01b20eac2f915e100be287802e83a3164c3ff41cf8a1e1ed20e5c0530e9507262bf86de838f02ac6c741c599aa40320e1c4811e5506fe1558fb48347116c68441a1834205cc0bc8910834336dc442419b8a363a8a0ccc33f02b1))) (q (q (ReplayFast.packedGroup 6 0x226c23588508ae323f42358a348ad30a7c39f456588d622822adca1108d623ca1ffc3fd07fe058a2aac94108d22a7a2a3c57f0b0227ea242c16b02d217121dec4851bf50e0e2c0857d14290c861c181ee84cb15f42a341f185620c8201ac28f03e607c41de826704ca00d2187c30f0589151e2bf858113f9150655d8a17133a28f42608a668a532cac59683b5198513ee05c81f289e325e453281f7143d13b62358a5a89b323b42358a0a89af2aac235894689ab157467b84ce898307dc61944b5879e0012239c09d1f8d11c623a838888df023c14a445588f63daa1b2c3650a6a4152223c46b13a11116397817102ee2272220c4230842028a09bc395026e11142208aa8888b0e5409b846b128a1106270803087f717343b8850f0a5a0fea219cd33203910ae28a8566806b175401a855e885316b481e441d86ca028a20dc5ad20650d6e1ad835d01451046049823c881311cc2ae43ef9c9a133a1ddc4c1089904de09b83798ee20de21d5ca5b08d624321d0c16d014504de09b839589ce00c21c7cf4b08162b521a8c5410a7e028a16ec35105f23a6209bc137129213a448e4137819213a401840c988d62ab204bc33d012d031e09b887e806300c42c48f670062031c78380c883ab0aa40b5816705120bca075ccd705e5032606380c9006203ac2c4817b03863d0c1c740eb80623fc422780eb05ba29bc4f7888d1236135c4dc408982e20222075c9e903aa2412064c0c9018e00c42c48f07089e13c40758f4302f606041c7c4cb03bb14540ee4293867e111a08ec33f088903ae7838ff101e2113c149838f023a290452189b1149227a44b98427053603ac75a411d889e3c1c08e8467072a29b40ac888a823b25f453b8a7314de124c213811c871f2c8c2a38678852726a44f08a2712d206cc14c86d28193031c01880c91e8616240bd818104fb09f428b81dd8b12173402083bb0acd06062408d9b02ca117a064cf071fe2113c064818108d210720eaca4113622914084887a8303241420488e4819323dc4d48a2313c228840848872809b0a4c69e40318742077401886b1018d00c620881dd018e173406482cd0b2a02dc1aa81d5009a0e3c2358a2312fa06044dc8a79092613640d9803109490e3e06385cd03ba16540ea8355009a19e405b89211176247c1f784d90afa401a064c43308220774063841b08560eac2aa846b12fa29cc1c789ef137211040d98115095203243a084630dc610a41df855114f1106e06381dd0ee210441d580df11a2106c45d43ab83ba0eac063443388d210ca220c29f12fa26e40d980c91eb636b2064c97d14ee03244dc443388ce246a214c50f0a5a164424d8429039d10ae06f80c68837200428a846e8777108c26342e1964601d417043798a2a0712180c3791091077618081dd06f311ac4464301909207760ee84330602077406385cd06f21fdc2358fb914ea145427684d908e10de618080c70b9a1352180c1dd018e1734235846914e614542d7823908a10bee296855c83bb031c2e687f7124a2474482891b08ce145448c846f1f020cf4228819b8b2611ec2e2415383ee3ff2063c2fb08d629ec17d846b0336031c0a9841103ba26e4215829912fa06cc5fa844085f7066c06381530822077449188d1053210ac45d83ef17ea400448f41dd859a16242e781dd06020cd4227838d0aaa412c25a877101f635a41bc846b14de22344be82fb14f10de642489171176248417dc0ef0ba504260b9810882a7066c06382fb0ab5031e06385651245031e208819b018e054c1bc846b14fa10dc1dd4379924a312c4688581100222ec68b85131ec624820a9c0c70822066c2e78ecf086e14441bc846b08d229f44be8a7914e6138c2c0849502a633c21bcc9251896246c45d89210b02119c24a90071232054e0a9851b053a1142063c4110336031c21b837908d629f41ddc9b9077625f21bcc55b018e249462588d103aa200445d40c7866a0de4235855b0ff6031a1bcc3350ec6031c47242418f4a170a0f5c33f08a9066e29481eb0822066c0c3844f048215942c485cb08d622340b88eb912fa13ec0bf89b90d1e0cc415186e11be616bc2bc8a791e7a124439483790606106a120c19b0b9610440f5892304823ae445d84fb1fe22342224c17102fd07ae22481eb1f3d106e4468a6f13de05c4809419b88a2106c20885690336106e48e89051896106a0f5c1eb05fa112622884490822312c2b4c43309c615962358a7a889314a4208841b0337066c219c46b14f9066e2d287090dc211a42358a73111a03e423d845d007e29e41df833d092a066c279441b924a246c42485a51f02119c384833d12321b8407c847b08ba24842198ea2882324742358a7483d707ac2278411120a21ec52289e9202e05cc0448ff1136110462aa855b067e1024235888d08aa0c0c4dc4409923621240ac891683d7112420d81eb1506291c48e8a751b4e27c20f5c41108120e8419f81ea889311441d084490a5324142358a448893156c2aa85a50e1219f429484490491156e472846b13dd155647b846b144514a62d287090cfa2f641ca833f049214a47bf455183ee3a922a4c0dd0041151e0b685319f8e0da21d0c3a114f908c623d82308a5304dc12041eb9e2e138c0f5452784f60a14051452587521ff2290c5910a6e17220aec15d020d147e699862489ff) (ReplayFast.packedGroup 6 0xafc153818718e6242c08d8444864f0a9c2ce822b061f03e4228421f8e8211ec11c8231061e1482072c2a705ee08ac10f8d770a1e1734296859d008a0394228859301060ef42e0877b095604b407680dd0a0d03966bb82a708b6120423f84cb01c9087e17b821f05df0a9c115859d0089087e17b82a7043e0afc2b884d91b3e0eaa10fc2a705ee1674228822b0a2200c47a284e7095616946f2870909223de20a0c5910a6e1332022c33109a640ac151833106e20cf41939029054e061c1928209028200140f3865105de156c022414185460cc41b8833d064e0c9425a9029054e061c0fa800503ce076c328821f09c6043c0a0421f830e0afc26c8007178105062d9865b0b0209bc2d087090e1e1c4c32985e50d2a087c246817f0282213a2adc007021d0dc6153864b0aca15ec33084c506e21a443858ce70ab519862718f810cc223ac18884691fce280407c8fc88cc3138c7c0858110fe3f9c32ec171117d15ee15f8f1709b115962bd85b30b02196c7f3856510ad196e42f846b107d192e19882a30c960c9c25ac65b024e12d232dc2a71215192e15383310c96242a328c1db15f5192e40f85b71be5191e08a8ec88c4318843238179128519267768eef08b9191e44486211229190e04e820d0655133624d8f0315f21332195c32502ca0caa30ec5131785149e29381ee8423146410846038c3a2162087c10f0c062b9a31cc1271f3912d660684b48c6f33e44ed804e83db0c5c0f64631a05203b422f462d947e07dc4cf46299f1e3322313c49309723b84252462584ba0a52311cb3519a20ecc666420b8a2239a410585048c4305cc0b88a628c3f08ac7ce461d914605dc444426384c613a427388a88c37216423588a288df02842374619813a022c14a4617888a220a30ac46913190b162888f4507cd03a616280e91f110b2625582c88c270b4c4374253990a0ecc63f410f84a604440878bc48c23159c2af8423084209a47158c750145183e28785668c17126c7c4440d874e1032301cc3715f9098e45984e51155082e131820a8a0f141c284806107cd0616046809d030913be66c8cd309de32c2294c5290c0518160c885fb15b5180e5978cc707663312162c577058918067368f271df517e626f88a48bef09742a145f592a22aca2d3cd1319910c0e2c583030b4d02c662b8c5d18b230041c980b08be73d0c3bc42d78b2a0b5a2f8c1d30bdf2c8c29783ee8bdb099c2e145e991d611a450045dd88d6237a11ec05f00b608f21a2c51700be016c64d823a85af17342e240f3868a03cc16b45d9867e0924099887e8b73132c2b142db85b620fa278c17312ed13160b883ba88773424092422b887608ac21d81370b4a1c243688f6d09b112de2358994887712dc278843b0342367c0c38023098a04dc2c0859f0e261a541b8833d10122b148148ce1178110ee25b843a89e312dc27845b59a663792262c90108d628e225bc3a3096e008c262828d0ac3164c22a90290e81150609b8f62895f04dc25744c5826e2c7a260c86908d6210225bc1370b3a0c1c58f8137030e0afc63944af8cea1c2224bc8cb08d62692244c90708d6294221dc1370b3a0c1c0c381a118e510960b98a5c878324ac2358a92827f04fc0bf43bb922605e44a0435d82f2242215fc2bf1bba220452d404d8a2a01320eac35d03a90cd62b983ba849f093c1d640f5815a03d200cc3330031083e2c9820e8403021c10042ff8b0e10ea177cf4309890bae7ee84b68597160c1e042c1892e128a15fc90d10a205e449d427b9dfa312446b4211847e08f413d82108047008c28c8be303760ce47b284ab091103362978b2306ae11d42b0402386f2008c2dc8023019a0e8c2cc82a105ee074c17582ef067a04dc07e84c10e8e1fbc7c088248047008c153c2ff0ee20cd42da80e9854e0b2a022c89908ce2282011c3a301d2033401182c7026e01142554023806203a40668137035e06e48158541057e0a9c257802308721604504846714210afe7c484911da903a615f800501d101163a387ef0f0e1f2460680450fbd0afe06682c1057e04dc2d287090da206bc09b8f890922129441985410992109469345978542166417b81d305de03f41e744f1922211ac52f4425824e0a32066c3a3019a0a8417b81d30b220bbc07e84c100b6021c04a8f43084a010c6a744c1879e0b1a16dc46910b90a3616d846708d624c20f9c99508d62312066c3a30982164417f8771066a03ec2e780cd09fe0a341c880c103e50b2e1e782ca83e71dc42da82a705fe0f3c0f944c18b2200c409b80e9181a0cc41518f3d1f1240a42488005205606bc1e781db1daa049c2d2870f0d4a15ec48584c10732393c73f83b90b92105419e803f12751306267844d0b7e2c72188c8b708d6258a115ce89141d03a609b85a50e121b4433e822b067a1dc42558f8917fe124425184d90ae2008414f80e90622045406e422b8b2213044e78f4308f608ac255844d1cfe1722260c13709e23d0c2cb890b17b2130419f87971f021c92278c4ab17fe13c42d58239015e1f6c076812d0a9113c609b85a50e1219f436882c9079e3db426c8571053e03a406e81150626092427840e9853e03a411585e9067e242a23bc36306c211da2e9c3630fae02ba2dcc2ff0b320a840e9835505d516d617f8eca8b67210c235886c8b2f1d5c23587c08af7)) (q (ReplayFast.packedGroup 6 0xb54671811b0a46178a063c20b121501f62c085a10e1219f428883cd177201f40a0811b11fd01f608d890e80e3009c2c0820b0046168411580711c521c243688511079a2ee4223839f05bd01c603880270b02082c01185a10e261a5411588cf1c5214441e681451772046c19840718416009c11580710b021684384867d00fa11a44d589b3067e031c124407d8b021684384867d08d626b40a089b480e3009c2c0820b0456233c46685a10e1219f40a08e2880d71444199820500e201ac02d848b05d60cac23b826107961422013c38b0416009c1158511079a2ee4235811b1419009e1c5820b045614441e68bb9023623ba011c20b0456008c2e68027066608140f08e6506c60d841e58338804f082c115807d0046084c27582ed05c2099407482f70b421c243348327045e0a646a0846b0b421c1c33987090cfa119c47c892719c6092416a80f303f6034c013422f841608ac03e82e104ca0bdc2d0870708d6238c47388e911de109c1174327841608ac03e890a85ef09941059019121616846ab87090e0e19f417b83570bb228c45168327146d0d5e497893d064e24a217bc9e5141a3f34117c4930dfd03a6105822b00fa008c17682e104ca08bc2d0870908d603a2176c09309a508be4e189a511ae26d44d68581022e168469c82488393122c1ab408189260722011c20b045614442e6807d1be60cec1768081010a008c11785a08047082c11582f7010a1c1c105822b00fa0fcc2358022810b1734296808503a20ef41b0833885ef22d423589568103082c115807d01010bb62e683c305c219e417b860a81032004714407d8a5a01f4040857305da01b2117c22f13410c462e78cec841704dc002843707e22004105858106210fc61058581092d082e7b1820a845f15fc2c0822f12bd082e21b84050416200425b83f0841720042e785111eee0eac07c83cd04162ee436a82650fc9101646e85110b9e3ddc20289a10b421c24368820b1c51101607c8e2881d3233446588d511b6234c14f80e884170f345ee801f0416128a1f9c99312c626041938988845f06cc11743f191ba2004462438b8bd211ac1c543ab8756119c23488be8757262423588bc8727265c23588c68717119c47441398b2a04e21abceaf1aa60e5a198c8db13b2256c23089cc864f124c2c2416f893a05ba026c5d5009903360668678863f001471c430386d61112170c50f05c10bde18f83f285db0fc440f41e1840a078457442c99e9e2f5a0b7c2ab02dd03ee1aa859501f50a9e23d8fe88187030c11f40a7814e398a075c0eb1f290a8e2208428853b0d9c20e427981163f6213bceed1c6a1422138c593089617220ecc19f1cf900561c9801503b1098629e853b014508e679f842c841f173c1ab904e83e303e42c9847b053a17141348543041e101459f41cd8aee09da074c4271ffd012e296850f1cca14142b98260804722fc23388bc800b008c198800505ee353a002c00505460e2c22887412052008c60681f080470bb422782a7000a0bb407482a105ee074c78580ff0096008c76685970c16021c3c6879d0fc220ec0c18bc681d30bb415381cd071608e47a180e9000907361c58f4304e20bb4002838b08f618c41538b2300463d0c0c38239059219440f38031039a0c0c087839d08d609e2181cabf133e0eac5348a3f187a2862176c00508a20a8e2e58302837715542358467126d00167f884b5000a0cc417b82a30b2a0d7c7df832701ae0bb20dcc4410acd001625a81b9037600120dcc4510b2612d4151833109c616d479e902908aa04ac00281b90c85138e01180f91f391336464846b13310ce628a85cd0a5a35dc22085b884e30ce40dd82c884c31734138826101c912d6011845104623e72255c63703dd116e5fc854287d3021c02743cf8736189a072c5cd0a5a039403643ab8c5a2af21c5c0231f390dc61de84ca868303b405242ef8f761fb2081c1d7020617b2163c001159204345af42a58f3e0ed43ba4281867e25c20f8c00503e20f3a138c6071ad2170a0a6c14d1821080e1b48240839b21e4459886710e2222463088b0832f1d3c2e2412f825a0594073c1670b89008e011834100460a9c025822b0a260ce45f181bb1eca12ac1f3812f03be0a04073412f80460a9c025822b0a262f8c0dd861d0406039e19c8f650041039672e85c08107039c5e98b07021a300a022c2f517c1008e0228083004614ac287850d0389020e041812f01ca2b84022412f825e020c150804501ca0e8c0cb801d09423dba0cbc51506ca07441c5823108660f44265844107c236ec01083cf039904be022850f010616541b2852d0b9a35dc036836708821572041c2ef054e08ac022852d0a1e1734138855d0372065c097859301061dec1e98e6484e30114153822b01ca343415282c6825f17342968421025e00bc2b9806d04e21702097cf231a5a02742438686808b0114150812f0b32008c24d8578843f05e432e412f81ca40ac0228595054204bc1d581af03720fa410f813706e10fa67a1821f8af234cc010412f843e0eac0d78137025e0dc62f98cef0efe11a440a412f808a087c2ca82a10b3a0dc42bc812f08a1087e072859d054e087c22843ab808a039476643718b2a0fa2105c49104150c9e6868c0d079d05063238248808b0a9c115859d008a0504153859d064e03940c3800718e6) (ReplayFast.packedGroup 6 0x9ec0c38161078d047e076851701a627343d581c481a7034c4e584db1371034e069814113a2047c71440d393a615f40a089d1136a1eac4e580231c6e16541b287130d2a116c0368d5301a505064e58145137226d41cf86cf0daa36ac36d870f02823dc44e94141807e113c71489bf0bae0b2c4d2814111b905160768333028a237467685cb02a9051607681451c5105561a689d281db26e40d4815513a616242e586f702ba27344df839b098203b44e884df084a2692076c15513a603c4076415d81da05544e980f102aa274c076853716020cf42e583c3093640042eb8c95136a10744d28399087a13044df80ef06de0bfc34840ed82ba27444ab815513a6272c0da89a503323e7c260824d0a363bec076844f137226fc1f784e501de076c20b81df065d09360aa89d30332255c0ae89d1139640044da827b078a089627289b8836b05540d8c5d713a506a60aa844f13a506660aa89d3139a06642c68f67136a05744e888dd0a3a255c13d89b909be0f120ccc9cd02aa274c0ae89d1137e066417e89a5098203bc08889b8833305547cf89d282bb05740d4803e82bb23740aa89d312ae3c1c4d28c77136a13040cc844f137d05564e58155023627320aac9cb00462c9c0ae867906be05520d4c0131c5105764e8813712ae05744da827b044a05fa0aec2dd02ab38a44e588dd092a255c01f81f702aa1b8c27c83bf087226fc2bf845a82ab04dc650411f8b9616243d58edd002605ec7838c7703520604052411189be0e6c088411383660a6c36940e182a621f4817403f90ee001451a815d1476288c27389ad050628742d287090da2168c16081b50362169438986950e22179c38486690c661f3c3e888fb049a038c070803f06e6044c2ed815508d217f43158b91023e050a141c15d1476288c0028a350046139c4d6880112da146417c82830b4606bc27d8c6e82bb175c20d815c8853024c676415d90ee28d451b844f1446136c5168a3713ca288c1cd815c8837400443b89e5143a113c516800501de26b404488fa877b0ef43958944877b136c26f89488503259c140897a8637038c4a142fb802610ea172c46b1099073e29581ce8547063c0114269961a042e0858af481d70e6c2124061855203aa02fc49905f612e2009c5cd00be004c0304267863616ba009cf431d92004c22240619c4a145403080410386081c7a18440840f1454172412586c21102030c5151f4604941e480610b5e06a628a848100820a8a02fc5151c4a099c1e68269040e06ac0d4805f077a145424084410d5e15721decfa3024909a61068fcf1859099e28a85af063a118a130c28f0efa0e24130842908360d6413485bb018a131a066c28f0199065e2de8196819b0714066826083af188c1de8ccb076a2cca0d2c26703ae069c0d286ae815302a40558c6a88b7150446e44558bba2742196c35f05520cb2074c3650b9a14542b180e91f1506f600e805f00c206f4289850a889706bc5fa419983323d1c7d740dd8122059c06e8020888f0c8c81243d188a60f42178c5d11ea9058e1d482f11dd9021e045808d010e122c24781628777172c2c48efb1cba170a181c1371001062e0af818a8547132c15142478776091a01bc3030c2d005601b805900291116093802081a30344296804c885b253c2358ab087430ff41d040dd8aee0372212c2cd02bb03bc088c3ad186205743768c7f17ee044459d441d936a2744137895685b7137c018404585b60112197cc1718460854613425384a60cbc1da83b116210cbe63d83b71619063e19782a9162e063a1fbc25507ee1a247c344058b2634c21a6c22b1f7a0d320e7c49b039e342c64a43f3959a2e641d98b9c84a7094c58a43f18ae615dc6538b0886071cbc181842487770eec0b984c514c105862c485cb01da05846cd419d833a00140de4341826e16820b4c08d01160da20b0c1690681057e0af81611b350f3e3068890877b0edc1d88b30872b155c25d4391861a130c052437184b62c021b3cbdb1622043460541358eea04d41d9879e866309141984357828e12ea19ccf0708a10cde422846b10ed0cc62fd8fb08657007c0de425184a23214645854b18d50c9e22d8efa826b04d4620813516ea2f3a16ac59b05a909fe156827e81f70d9407d83551e960a3c238842885f7119427a4219843232a217bc5f9111d0bd60b8892885c30ccc7df42df866e03ea16dc00105ea086c5f44117822e272216ac2ad207509862d485ad072109261c784871e95082e0d9820a845f1b54253420b89b60f3a0fdc2a906be3aba0f0c05f00b608ea079c59506ca01b406380e986ce1102069c5cd0a5a183c03685c102da110203ec07d08a1031e2e682fa80fb1734307852d03a235dc1b84071837a067471e402788fe4112011c005072a082c1158023004e01c403e80c70b021684413880116f6038c0d7806b01a60b6c38486d10a220f345dc839f08d6264a069c20b045601f4038802716f606bc03588010046031c3cd80170c29031e2c085a110022dec38481af0da201ac46383ab0a220f345dc839f118501f603e8071004e1604105822b0b42209c38480e30cfa034c06385d908d221d2069c5810b421c2433e88270a220f345dc80d30bb211ac08d8a3681a711ac08d8a5c80fb01c40138581041608ac27585a116f61c24383867d0ce601f40638bd9067e)))) (q (q (q (ReplayFast.packedGroup 6 0x2b441882a30fba2bb416e40cd8e12045c05680cd004603ec07c85cf04262b8c68a40f98dc2016402b84f91fc20a2c2b684f70a3619f402a80570b9e16442e1833d06a60c5407c803e81f702b401187090dc219f402a805701f63f8414584f70a361f0c3cc85690b9e164456c87d481f702b4011882d01fe001407d40ff815a008c07f88110e1219f457680ad0046014400b87d481ff119c40c40fb815a008c3d640cd815a045c06680b7022e0be408b87090cfa0334004805105bd002605682a30f262bb4004878e819b1c2433e80050f5a2bb40c787d481870574056c13d019a02b4061846b0f29033606180cd01f611ac39e40fb800a03ec05e80ec81f7030c0b880ff00aa014c07181430c6a34d47a6846b10463c1c3df40cd8186014c02b8ebd0cae1a4c23584490e79030e09180ff0b9603ec3b480c30eba1dbc15980ad0e9a014c02b80cd0b5e0cec3b080130f0a09bc75e84150cb21bec2a9877681f7119c3b740ad81f611ac07f85cb015a3ae401f40fb815a03fc3ad85cb1d7102b609e80fb0ede03fc05687650e4605642eb875481f711ac00280ed01f6001407680e30e7904f60618117822e1f9a091c0050ea1045e235875c82031e0c235882081ff1e2c235882881fb3304638836d196903ee7638aec81f311ac3ad40c3818631dc235878a819b144437340c398ee20a200cc2050a2637d400c40b7860604dc06685a50e261a5438785e5016e001406188cf1c52084c002848d08aa004c06cc33b1cb502de09b85a500462b54002851b019a04dc40080b708aa1c3c2f2854f01a3105401840b7804604dc4008ad50a36001406180b711ba169438486e11ffa054c0fa8ee511990336002830301d9030e09b880108d60b2a05fc0d108a100d601a8771019900d605f80350ee203ea05fc3e9031a098205ec46b0ea1021e16c80ec80730bbc1b340078072001c305801b015a02fc1768093017a30bc24d85370692008406c80db0ffa00142898e930b2610f42908087030e06a414b83db047e04f40d7804f15ba13041318cb910b1001e01c801b017e0bb40568006817b006c01c80bf05da02b4003826b017e006c01c80bd015a144c049853704da1434305849b069207d411182270042036406d81a9030e030c56e813d066e211c2f58842800f001c06ec1a9030e31cc1b88023057d02fe7ea8038817b00e410283e30a26164c00d80931be603e417582770b6e11341028cd71d8a0ca41588363020100e601c80ad8b9610a201cc01b012600e4188822a8073024c188801b035202b402e85930126146472d80bd0072008405f819f1e7e0f6c2084039800a40a41b881870352164c00f80db17aa379401c84a101ba048c61c847b087212f413883d31e12094206ec2cf025a059413840bd80ba061c1b8848b0c7213245ea82c118e502ce08b89ae815b1d047ce403b815a02cc594401b803600ec0de81410b36076200dc1bd1ede166c01d819f012602f40e980fd05e6146416a801b028207340d880dd08720f6c0f2823a81bb05940498fbb025902f60498519037a132470581e10ab23d1201dc519012608f40d381bd0282166c01d82371e7e11e40e981b08077024c11e803b034e089c0b783db017a06f42cd8f6f08f203f413f83df01fe068c0a780dd087a3814267414f837a3dbc2cd845d066a08440a782f28347120c20640ff8b3612f425f8cdb089900ee049823d034e06f40a0859b0822095c7b7864500760b841af81a304e234ac07e80ff04020d4201dc59b04ae19140df803b03a608462cd84cf08860a1201dc4bd097e06c401d82e1087204aa0d8c59b01fa09fc22382f2834f00c428c80930b3605040de8f6f09423cfc11b826b034e10cc22781b10c9233ec221809f05e60dcc095833d1a3608444858ad31f3906c628c859b028206f47b784a11e7e10441ef809319da030c15081b10a510a8628c809301860a840de844f0282166c7b78ced09423cfc208823707be14a41c2828706e20afc0d0800710790a860de81410b36094c7b783df05421282142c3a705e60a141ad42118422001a150cf3f0821084628b828701860c820dec2ab055a06f402d8020837b0aac15482a10282024c1088519091e3d1440981e08283050415582ad0126144c0de823d0041030e05c80c3009d06f60a08577000a06f4247814183f63dbc24f860b000a166c04980f9028209fc010834505890dce1bf83f086e31884301426384c60c02197c35505f23062183c08d1ba50b261648eb481b303647c442ff88d603b20e3c245038d0b76002845485b3371c01f42cb800a03b2160c00505820c044dd80e312490b0621684db13ae22ac071894a850709741b8425982be36a2126c15f0e4d087e10f883f10b605dc42f421f843e13c445c423184620f94718423198f60fb464042258ba2145c6fe41b59b8600fa099c2d90266371a0d8c387030d064e12181931e1d06a60028306833311ac01f415d826e16920aac59508f608c421c8e1105520d7c69587eb0b560df458e400380061492068cd7701a1047e04f811e818f143c06340038a72000a0a2c01b0c2105061678258823f02841ff40ed81a610dc07640d381a6047c4e882251395034e0a081b10b4a1c2436889cb01a62734714841f1eda23720a0c9cb0282008c4e9414181da14642e58eb7136a269422789bf0982) (ReplayFast.packedGroup 6 0x3d2c0448023022a04dc1c1859f0e121b8433e845d09b2135c2b883bf015900660448f4b004604dc2e7845f022a11741df80a90a36006410781f104ca167c38484d909ae15c433e86e1015b15a44cd84f281533d2c0118089026e173c20285c70a8e0cf42cf84d9031215c200cc089000a117c2e7801906b210fc1e4854301520cac09440a981120d6421f845f0e7202a41bb837503d902a62e7809387b216ba00cc0af0032150a044c2a7074501ee2e6855f0b8610242e04079836a03b203bc48105ad01d62e685570196170c2e0816d04b60e847a1848680db00e40878253076e0ec40858ade80d7074c39487e280bb052c1f580b5069e0166317805880b71e5c05b881a800300040e0405980021822021c44f0b12015402c803118ee01ac6a681e905223c1c30080431b363bec03685570962017402d8183026a1daa021c05500b2010c0788291159e0e54684851505c501ae17881df0a5e2c8c20185ee80b301543b881dd00aa00c42e5800500b23c1c03687db00d6136c4e28a05112e2a3454d8109126501ae02a805901e23c1c021800500d62714552898b1ff22812035c05500b23c1c0368b010a36172c3ed80430062001403a806b134627dc2c1820a80d700c4021805500b23c1c2e5806d0fb601d4249800500d601bc260406b8062010c02a80591e0e172c03687db00ea124c6cd816b02be31dc002806b06f601bc07789bc80eb21744b080eb12fd01b602a80f100b231dc0218031000a05b41b18efb0a3601b426d849300ea255442e896112d601dc07188bc80ef010c002895518ee25d415d898880eb01dc03a89b31ff2295a03bc9a3140e044c4f1407580de23744d5829f023901be0d98f511d5901b64e28a5514662a944c58a0505360a4a02cc0751645010e02a858900de0164021852d00da05b477d4043808601541ef8224808701540218c0480e305940b38d9a808700c42e580550a2e01bc0e2824f00b2057c04f85890666024c021812f072a01c423582d104962a2a038c9271266136c0a6406f901e11ac3b5405980aa09f4210822480af14540dc4047808e12ea02ac05505ca225202ac0511f3e0c1422782fd00ae015401884e50b9616240378a8b149e27dc14c807100b2043427e833d1dcd01be01882fd00aa1394037807101de0e2a038c031082a172c2c48197186a18a4607817306b901be17e8a53140203bc044892e80d7293c4f580eb14a9015e17e8055006213941828057017209340f381e903c6113c1c6805900d601bc0778a0102f227aa037cc1718362dac6138605095a0442035cc0f1706314c62f8c6b01de0cc202cc5cb089e16240188a8b149e10540bc8e0f190a09bc1c88eb912fd015e182803100aa1394227838d15fa01640778a8b00ae293a02cca0113d6015e20a8179167a18a458a40558bae22642278a8f141200144e38a9f021224da029cdf7126101460028e288077085c10d8c8e803311fc5dd85c68023370c19b400d830a11d2004c03b01522e0a000c0ad00021c240ae4001800a00340d78009000201ac0614001800219f4056802301f5000600480010cfa02b41a0857f00222bb400387cc8023030c0a087a6801b00340088669015a008c07f4011801207ec061400d800202b41a0867d0cd2015402b856b06260adc3d04009815a002405b881908d61dda004c79508d61d32000c00100120dac00280bd01a5000633e865300a6015c1598aed000200343c9822101f5003600082b30cfa03ec06180ad0b3a008c0a084508003006405682b30186014c02b8511000201c40ce83db026e2e7a000c051001202b400c867d15da1b0c32986d1018613ac02a805900a6015c006856d0ade0a640088137002e01bc00082b5094e2e2c5b68799102214041918ebd08b22e3c1fb8b8680df004402a805900ee0f6c5e682b51885004600883db00b2015c64882b517d500460298057170a0ad4000400d801202b4028801901860dac2ce800d0412008400883db00de01dc0d4827f08a101de1ed8009015a016405d8323045a04dc65e8ccf06da320a037c00900aa016462380bb064608b407e401180a2030c1048021015a005c245805500b2014c0088ba916e2140c1e58163063a035c2bc8ba71be62d9c2d88bab086a055c0118de5100d004602880c3015a122c02c8053002204dc2ca85790a062ed2008c00906d602b42ce81a8801b006438380cd0186014c02c805717360f2c00480510916058c00b83d303962e5400683e7004204ac0d6816502b6077c5cb8b7906da2e4a006c05700a6072c66b8b6305ce002433482b906d604840068b79030603041f98acd021a0c02006c6690d86015402c8dc9001a10d475d8736801b02b4037800d00f601dc03c805300ae3eac00883a509c22e7a066c0c30a2202b4028805500b2015c1ed83df188a39a465980bb0922126c1f38c6309ee09dc06b857d195a36ec61085e1164a10c407a401980121c4c34a8669018601440e480c3066637cc00481af056e0a5c757833d06de09ac1a183db0031030e06180ad026e04046578eaa8187030c384867d015a00241b5822b000a03ec15480c30e121b84056800906d608ac2ca805900ae15e424884f910590026056815d022e1c2433e80cd01f2001433e80df024619f40568023016e0022091c6b101f503fe3e18ead0f5903ee57b87ac81f3)) (q (ReplayFast.packedGroup 6 0x366c00c900508da09e40388485009e08e401e8069044a075c03683370106109c03e40698b12013c1bc860100ea01a2041c005066e130414d807d010622945de88a681070014260829b0f6e218c02e88ac80fb122419f886a806b012c01380170b1200d2035c017009605841bc85890c0205a402785cd007a03c411c80050a2a3b74020836900e201a4143833a80d3145400280f1006216241bc85cd0a8a12ac03081af03b2084c119829700d601ec152807d01060b1c59b80690bfe198c13a82450486315203ec4c110aa1b4c428407b821e2c540538b8280d700c415f81a1006e1b4c26d810f0981012e63b8016807b357c08140279e86009c2118017007a0604258403d8a2a005c2c4807a804f14542e68567002e1454705858902f606042654017802e010c05f8017008601f401380170086012c2e6800506760f5201ac0e508e600f2013c0170802010a00bc007000a00d404280b7016a0a7c27580dd002e1dc41bc80df0932173422881d10b26025c23d8005016e0de406f8499004e01ac28d80b3187500d6003809b0112005c05d80af0b9a14542d780eb08d200d4084801b06ea066c043409b801a03cc1bc80df00b63fda02ec1b31b8619b433386e51b560a6c0704017802e02a4235805c802f026c051800706f2037c2a280ab015e02b407480168157003407a80c1001a126407c801b1ef603d40d981f70536195433f86e3044208742b4902f1ffa15440558119068e36ba07cc1b31b8219fc371856902ea154207ac1ff1f5d028e00280d88137001c002837901be02dc051800d0136126402d806e81e70a6c14c809a805f0de467085cd005e15cc24f8102812f34c42e2851b012d03b66478b89042e325a006c00d155d03ae006861a8167003405940e9801a0a0206fc00d0859037600689dc81b300341eb40d7801a09ca069c00d0999033600688d8819300341ce40c3801a3e72060c00d0fe102f600689528177003446440b7801a26ba05ac00d134d02be0068998815b00344bd40a9801a284a051c00d12e1026e00689e6811300344b34087801a261a042c00d12b901ae00688e080bb003447a405b89b600c2021c00d0be9005e228800d08ce006c30d874102f2026a006c00d002e01ac0028084802f010c006801700b60c240358087121a1dcc460805d1291021e0068017011213b400b808701910226035801708d62642043c0430062016c184801714fe205c02e405b802e0a34018808700d61674187805a810f01ac006801708d624344608a7f12910206154857880b705743848669000a167402d405d859a04dc0ae870f0e26179434a8fed19ca05fc7e8825500b901e628780f280ef0a7403b80a2802f005c035c59d000f001c228404d88ba006a011c45f0035005e05b80230b2a057438486d1026e005c00d8f43091e01ac251401788ce008c0ae87090cd21b4409b8005002e03b403c811b13262c9c026405b8092021a00bc0b70102022402d801707550226233801b1e86005a040c0b703e612bc0ae404d83663db44ca4049809a012430d404d826e0034026815d00b6165438487130da21a54247857909220204042c08501b1020625189911276296c09f8aac80d712442bc4061863e07ba02cc3bd0061015642584271086212c42888530532161c1fa40538616083c1064043804613640068088807b14b4399401b8036010c146401b815a242c00d8aa100a62a7401e85411531014e00d8aa1007a24bc00280ed015a0154018852d1532014c04284e702ba415401f8709067a19a433e80a880373e74235805300aa1dac49880b7117a006c1438927006217c407489330a36020202ac1bb015a242c02a846b0062105402c893909d2169438785e519ca22f449880070046046c49389330afe2c9c2a0893480b3016402a846b11f2172c2c7884d11d20564227892680ab016400280ed125e00fc54c8055154204dc1a5889480b3018454c804300b10186235806080b301ac05680590c3d01ae002806100b201ac5048aa708aa160414c8d59113101ae056806b14b202244f5406b871600c40568051053202245518aa109ca05dc20a8e0f04d609bc4c783e3072e112c216406180b202b44748061011224e2030c0551261016602c85d71f39016602c833305c207ec00d81bb00d602b402c81fb03760d7c2ca806106662a741a681d3153501ae056835f05523d4c235834d00d624ca02cc3090062057438986950e1e179409b82cd015a242c0dd83ab19ca3fb40bf8fd11fa60fac20c825502960d3c406805880a7008c02940ad98ee00347ce4085810a165409c835f05ae075482a85330cf2004c2438c1f055216d478c832d03560082042c089045604dc01180131406143c3e28085038a27ec50a8031073607f450540a982663b02044c137059a167406e404d801a08aa024c31b01d900662e2840b0b85003600c804d06aa3d2c3b88049011200343d1408981120e3c0248cfb06aa00c417c8389031a14a2024cad504ba1dc47a583550b2a022400c85cf0152007c155828f0482012411482488153063c3b88f4b06aa165400c85cf025e0084247804904fe0922024c16b0091022600c804d00323d2c1aa81511a320cba026c0230519009e2e785c3009a12ca00cc01908f60e8a00cc81f086e173c00c845f0112146c2e3804d004e13fa044c0191646) (ReplayFast.packedGroup 6 0x8e03c80a90186031c0cb800100ba02dc009804b007204ec035802300da035c01c804b01a22fec59e805708d6009405a817d019632fa036c04b0026005a011c0a9201e03bc05d85bf00e2008a035c0010152017405b80790186031c0cb803908ce04ea02ec079006701bc1d4400b846a002c07980319706317c635860518a500462bb8fc2800302a403c80d9075a004c00280c3018e02dc01e8047000202bc186800d015a0f741ef83d305d2006401981ef00c215e40d782130922004403d866d045e0372000c0b70072012c19b80a501ba016401b80d7053601fc0298bf50062052459d8ca301a201b4035800110d9011e05480130186031c03c80b919f2013c046808b00f900e6023805d0071015e6658cd100ae2cca023c04b05de011c08740cf801603ca044c1e30111032e0ef8088810b079c044405d810a01d402e8ade810b2b9c0348bf6802b005400540118022130203fc08515f901be29f8407019d016606080e701a60bd201fc079018e004c03f805901a22a444fc8891092601bc4c08eb9007e07ac494405980f2031c00989ff152e224c249806f130a3ae449680e300b101f607480190a2201f2018c03120060e7a05ec0cb0179025e17f80be80b303044ff8893145e0aec54a403380b200ca043c097010d006604b8018802f025c00b40078506001a01bc097006d01c6038800681e7025c10f40f1800e025c0c540ef812e0eec00340ed839e001a075c09702d100be017800681d3025c10140e7812e0f3a072c0970c31038604b862481bf025c0d040dd812e0afa06cc38d000d035e04b824681a7025c30640cf9df6001a066cb01000d032604b833a818f172c00340c58b16001a061c589000d030604b8488817f025c46740bd812e0a5205dc09706d102de04b8186816b32946428c3504be3342015c02b043618fc320863b0cbe06dc028863c8167025c23740af800e162408f8ff2815b00342d3810e815726444ac8965118204244c140a98bae001a053c46b059221b2052c0a51152016c45740a580a20bda051c357000d026e03c8cf6812f31dc00340899f3e001a043c333043d021661880691869006605280191c362b42041c043009901f602183e08063014c16d8030803300645684079889e001a03bcffb0209012e0258c7b190a015c588404b809601a403a8b1480972c3402e8c7e808f017403a82688067013400d80db0ea50076432805110c10056565805700390036009800d089e00cc1fe80470b160c341e98ad1002a006a019c00d0066113c67b4033801a011c01983dd030e3d841c08ede806700cc00680470b163d9c00980168067003422780470b1600cc00acf67002900ce67c802307a601e4019805718f2115c61f403395fe115c5874015801a004c1ee830d002a01dc019804a80f32c4c02b8c7c8067172c7598d9a802b0034023858b00260c3467b862907a60f741ef840f0ee201346818033011a03147cf80030b9603dc2d78017005204a40678014805300ec23e4015800a01342368645067608d40d781db0029005e15f8051048d00560028015098204ec3378336802b0b1c00b8ad7161e2c345828b030052065400a401780ae2ce2006c013002e003202cc2670035011e03c801318ee016404182cd07be0c3403e87710b12011c2e58259089e33e4083803d010a01841098eb9048e02946818169180e2c2c5be80ef014d016603e808701060b341868771067e162402385cb19f200f40308eb903320162043ca6b00b6299a042c3c100b62a5a041c07d0026175c50b805b00fa175c0098a1a80fb01f416d80510bae285203ec54505b60144554800513aa113c1e088a50212016203cc0df00b6003203bc3fd15a100c61dc803080eb0ec4018406d882600c2035c419006101a61d9803080bb0edc0184057876a00c2029c39b0061014627280308097114c096401b88c6006a024c3c90035010e1e6801a808311fc00d403b824e006a01ac013048100be0098326804f14540a2401d81da00745cc82151745007601d8218800f030c0038451002605542b04007800a036400980c3083e010c00380d3001a005c00e8ff70536035a00ec00701a6030c20f8043000a03640098495036612a434886f5002e3fdc25282970db22ffc3388053057a0334024846b091a02f200bc0310192139423580bc8027004c00b8f07003a006c0098bd10b9a004c00b8595004e010c0068007005e007400d805d08ce02ba017c01d00a1009e00983fb002d007600980170b2a05ec7a1801d0116132c2e68013002e3d0c00e808b06ca015a00ec59502f60d9403b40139c4a004c2e6842b0522004c06385df000a0bec604401386f21734009801d0b2a307c1af82a900f2384414481d5004e066c19c401d80260de42e6802f006a402c08182af003a0d8c0738288803b0de42e68103003a110201ace25002600bc1bc8ce10b9a15d43b880410b5a00d409283248083004c0178589000a1dc402082fb088204c406140139c4a012c03480130b120182009c0130386030a034c01306c602442ab83950c9e1204061404b8d96004a01ac363013a07e40b38ae8802700d4050853520160d842c9864f0026121a01ac7710881009e28f812a802f005c227804b004e005c2c485cd006a13f40af8531014900d601a8379002e162430080310096009c00d85cd00d6))) (q (q (ReplayFast.packedGroup 5 0x2bac058401b8002001c06380c5091611f400f801900263ae418f80b909ba15e424d804f011a08340058089095a02dc01840198022001c0628001018e3ae418f8013001202dc02580dd0006005c07981b3193e32740348b1a801f004400380c50002031c75c831f0026002405b80950142023c7c680b308fa013c2ef801f00960834005400d800e031418f400b802e033a004c013000e031406380b700020c241838eb901360c7c05e800f19f200341ee80091e8a11f4245801f0af2126c106801501e62f7c6358c531706319401680670325000e0028002800f001c67c84dd000e021405c807900160ebc00080c70036016401b85830032014c64e8bb11976086c079808700e608d47dc80df03ea035c28e805e8037001c04280b900f2002c1d780b7003a00846288c6918f62e04044801a8043001c04280b900f2002c1d780b700ea2dfc6278c670a9a02240e38c56803b001c04280b900f2002c1d78005016e321463f8c6b18a62e0c054808918be1814029803f0181006e62d8245032200ac725401980b60372005c007011e013a003c079075a004c00580b700f202a406180c7032e00e405280050982012c00380011d7203cc06e80a700a9002e06180130002031c1838eb9017a02a401e8060800f002c0038083005d002e00380490099001e02080790016006c35e83bf0002001c19980430026031c06180a9007a3d5c05b831f03de028c02580d7006e037c06e801707f1002e0008007066616b47ab803b06321db405480cd034a030c009831f03de028c21780e0800f0004063800b00761db47778df3018e030c054803d0026000401d8f57016e01e475c831f03de001c05185f7006a012c796801700b200dc06f805309dd002e00d80c70125000e13d809680030014054800301120fa400880790186031c0cb8001008e13440e6811505fe02fc46588cd04f60b0a001c0050152004403c80010982030c0638197001603c4001401180f200cc1d6400b818600140548079011e0ea406380010982065c05b8003807200340874001800a02a40618019000202dc2568013018e01e40cb80b9010a0fa426e804f00ba022407580031e3e00447e184cf04721524248851b046a04540058017003a008401180450132018c5d080e305a6238a011c0ab00a225ba010c013046a02a40028079004202ac028839280430a6c022809900c62e8461d80e305a623c200ec235066e007414d809900c62e8461d86128033001405480c3000202dc00980c700f2065c02e8f1f004602bc1868307001a0f741e983df003203bc08785af1e8a006c010833701b60c5c0648527042606bc03d80d501b9) (ReplayFast.packedGroup 3 0xb24040807700c9002e365800980320fa40638007018a0064027808d0172137400880011d720c7c0098009016e11f4245801f0af2126c106800b003600740078c4f00ea314200ec01b0026001c0628001018e3ae418f80190172137423e801f091615e424d804f011a08340058011001202dc634807518cd003e0098007018a00040638eb9063e006405c84dd08fa007c24585790936013c046820d001602dc184800f0bfa19345c8819316f1003e0088013000e031400080c71d720c7c00c80b909ba01e423e801f091615e424d804f011a083400580b70012003c05481070a9200a41e8823115a202242568d970c82)) (q (ReplayFast.packedGroup 2 0x39419980cb150e174a002c00300f2031c00380ed000a000475c851505f6032c103814709a9000e0048091018e001c06280790002000c076851508fa122c2af81210af2009c55c4003818e000475c800b016e001c0628009061a012c001808b013a000403c85df001a03cc00a8f3f041a037400b849b0366) (ReplayFast.packedGroup 0 0x790012027c1d48009000e00040638003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26600 : (runProg 6 (evenMask 217) (s26600,get4 s26600 0) p26600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h78 h84 h98 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26600 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4506 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1054,(R Z5481 u112 112),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z7189,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3382⟩,⟨⟨(R u7 Z315 7),(R (R Z4832 u76 76) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,(R (R Z5695 u100 100) u114 114),Z1217,Z1217⟩,⟨(R u127 Z2443 127),Z7474,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3594⟩,⟨⟨(R Z540 u76 76),(R Z4975 u78 78),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1433,Z6772,Z1433,Z1433⟩,Z2761,Z3840⟩,⟨⟨Z783,(R Z5278 u112 112),Z783,Z783⟩,⟨Z1644,Z6941,Z1644,Z1644⟩,(R u57 Z3022 57),(R Z4106 u78 78)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4659 u112 112),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5523 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z2059 102),Z7232,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3433⟩,⟨⟨(R u71 Z332 71),(R (R Z4886 u76 76) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R Z5821 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2556 u97 97) u114 114),Z7613,(R (R Z2556 u97 97) u114 114),(R (R Z2556 u97 97) u114 114)⟩,Z3649⟩,⟨⟨Z637,(R (R Z4998 u78 78) u100 100),Z637,Z637⟩,⟨Z1485,Z6818,Z1485,Z1485⟩,(R Z2847 u63 63),(R (R Z3974 u76 76) u78 78)⟩,⟨⟨(R u65 Z847 65),Z5318,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6983,Z1788,Z1788⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4259⟩⟩,⟨⟨⟨Z141,(R (R Z4735 u76 76) u78 78),Z141,Z141⟩,⟨Z1129,(R Z5589 u100 100),Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z7302,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3501⟩,⟨⟨(R u71 Z365 71),(R (R Z4931 u78 78) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1325,Z5866,Z1325,Z1325⟩,⟨Z2655,(R Z7735 u28 28),Z2655,Z2655⟩,Z3722⟩,⟨⟨(R u46 Z667 46),(R (R Z5039 u78 78) u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1556,(R Z6884 u74 74),Z1556,Z1556⟩,(R u127 Z2869 127),(R (R Z4026 u76 76) u114 114)⟩,⟨⟨Z935,Z5387,Z935,Z935⟩,⟨(R Z1893 u38 38),(R Z7048 u74 74),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 (R Z3258 u125 125) 127),(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4778 u76 76) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5635 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7427,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3548⟩,⟨⟨Z446,(R Z4950 u78 78),Z446,Z446⟩,⟨Z1378,(R Z6742 u74 74),Z1378,Z1378⟩,Z2674,Z3803⟩,⟨⟨(R u71 Z740 71),Z5214,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1594 127),Z6903,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2927 u116 116),(R (R Z4075 u78 78) u100 100)⟩,⟨⟨(R u84 Z1002 84),(R Z5419 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z7083 u74 74),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z3327,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4602,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1067,Z5485,Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z7195,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3388⟩,⟨⟨(R u71 Z319 71),(R Z4836 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z5705 u100 100),Z1222,Z1222⟩,⟨(R u46 Z2458 46),(R Z7486 u116 116),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3612⟩,⟨⟨Z545,(R Z4983 u78 78),Z545,Z545⟩,⟨Z1447,(R Z6783 u28 28),Z1447,Z1447⟩,(R Z2769 u125 125),Z3859⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5285 u112 112),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1653,Z6952,Z1653,Z1653⟩,(R u127 (R u121 Z3045 121) 127),(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4667 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R Z5529 u100 100),Z1107,Z1107⟩,⟨(R u57 Z2097 57),Z7258,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3443⟩,⟨⟨(R u7 Z336 7),(R (R Z4891 u76 76) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R (R Z5838 u112 112) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7636,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R Z646 u78 78),(R (R Z5022 u78 78) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1497 u125 125),(R Z6837 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2851 u63 63),(R Z3990 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5328 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6995 u28 28),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u126 Z3201 126),Z4282⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4739 u76 76) u78 78) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5593 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2233,Z7378,Z2233,Z2233⟩,Z3517⟩,⟨⟨(R u71 Z369 71),(R Z4935 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1339 u74 74) u122 122),Z6716,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2659,Z7776,Z2659,Z2659⟩,Z3757⟩,⟨⟨(R u7 Z710 7),(R (R Z5044 u78 78) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R Z6888 u74 74),Z1574,Z1574⟩,Z2885,(R Z4042 u76 76)⟩,⟨⟨(R Z942 u20 20),Z5395,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1899 102),(R (R Z7058 u28 28) u74 74),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 (R Z3263 u125 125) 127),Z4360⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z4792 u76 76) u112 112),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1175 71),(R Z5641 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7439,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3564⟩,⟨⟨Z493,(R Z4958 u78 78),Z493,Z493⟩,⟨Z1388,Z6748,Z1388,Z1388⟩,Z2683,Z3818⟩,⟨⟨(R u71 Z748 71),(R Z5223 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1600,Z6910,Z1600,Z1600⟩,(R u57 Z2939 57),(R Z4091 u78 78)⟩,⟨⟨(R u84 Z1013 84),(R Z5431 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),(R Z7107 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,(R Z4446 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4627 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1075,(R Z5491 u112 112),Z1075,Z1075⟩,⟨Z2035,Z7201,Z2035,Z2035⟩,Z3415⟩,⟨⟨(R u71 Z324 71),(R (R Z4869 u76 76) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1227 84),(R (R Z5796 u112 112) u114 114),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2507,Z7506,Z2507,Z2507⟩,Z3616⟩,⟨⟨Z557,(R Z4987 u78 78),Z557,Z557⟩,⟨(R (R Z1470 u30 30) u61 61),Z6788,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 (R u102 Z2806 102) 126),Z3863⟩,⟨⟨(R u1 Z814 1),(R (R Z5292 u112 112) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,Z6964,Z1658,Z1658⟩,(R u127 (R u121 Z3055 121) 127),Z4198⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4683 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5559 u112 112),Z1119,Z1119⟩,⟨Z2204,(R Z7276 u116 116),Z2204,Z2204⟩,Z3449⟩,⟨⟨(R u7 Z341 7),(R Z4899 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5845 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2620,(R Z7671 u116 116),Z2620,Z2620⟩,Z3668⟩,⟨⟨Z651,(R (R Z5030 u78 78) u114 114),Z651,Z651⟩,⟨(R u126 Z1533 126),Z6849,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2858,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z873,(R Z5340 u100 100),Z873,Z873⟩,⟨Z1824,(R Z7020 u116 116),Z1824,Z1824⟩,(R u127 Z3243 127),Z4298⟩⟩,⟨⟨⟨Z194,(R (R (R Z4745 u76 76) u78 78) u114 114),Z194,Z194⟩,⟨(R u7 Z1146 7),(R Z5618 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z7406,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R (R Z4940 u78 78) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,Z6724,Z1355,Z1355⟩,⟨(R Z2663 u116 116),(R Z7789 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R Z5052 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1580,(R Z6892 u74 74),Z1580,Z1580⟩,(R (R Z2900 u54 54) u64 64),(R Z4059 u78 78)⟩,⟨⟨(R u84 Z950 84),(R Z5400 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1923 u97 97),(R Z7070 u74 74),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u126 Z3301 126),(R Z4395 u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4811 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1202,(R (R Z5674 u100 100) u114 114),Z1202,Z1202⟩,⟨Z2406,(R Z7447 u28 28),Z2406,Z2406⟩,Z3570⟩,⟨⟨Z509,(R Z4962 u78 78),Z509,Z509⟩,⟨Z1392,Z6753,Z1392,Z1392⟩,Z2738,Z3825⟩,⟨⟨Z770,Z5233,Z770,Z770⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6922 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5448 u100 100) u114 114),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),(R (R Z7130 u28 28) u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353,Z4461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4651 u112 112) u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,(R Z5497 u114 114),Z1082,Z1082⟩,⟨Z2049,Z7220,Z2049,Z2049⟩,Z3425⟩,⟨⟨(R u71 Z328 71),(R Z4880 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R Z5817 u112 112) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2518 57),(R Z7520 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩,⟨⟨Z615,(R (R Z4994 u78 78) u100 100),Z615,Z615⟩,⟨Z1476,Z6795,Z1476,Z1476⟩,(R u126 (R u102 Z2818 102) 126),Z3875⟩,⟨⟨(R u1 Z827 1),(R Z5296 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z6975,Z1765,Z1765⟩,(R u121 Z3059 121),(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1125,(R Z5568 u112 112),Z1125,Z1125⟩,⟨(R Z2212 u44 44),(R Z7292 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3472⟩,⟨⟨(R u71 Z361 71),(R Z4924 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5855 u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2634,Z7713,Z2634,Z2634⟩,Z3694⟩,⟨⟨Z657,(R Z5034 u78 78),Z657,Z657⟩,⟨(R u126 Z1544 126),Z6866,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2863,(R (R Z4021 u76 76) u112 112)⟩,⟨⟨(R u84 Z892 84),(R (R Z5356 u100 100) u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z7040 u74 74),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,(R u127 Z3254 127),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4749 u76 76) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z5630,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),Z7417,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3534⟩,⟨⟨(R u65 Z427 65),(R (R Z4946 u78 78) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z6735 u74 74),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2668,(R Z7832 u116 116),Z2668,Z2668⟩,Z3783⟩,⟨⟨(R u7 Z725 7),(R Z5202 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1589 127),(R Z6898 u74 74),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2920,(R Z4066 u78 78)⟩,⟨⟨(R u84 Z997 84),Z5409,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z7075 u74 74),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,Z3319,Z4406⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4824 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1208 u20 20),(R (R Z5689 u100 100) u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2427 u63 63),Z7468,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3579⟩,⟨⟨Z518,(R Z4971 u78 78),Z518,Z518⟩,⟨(R u84 Z1425 84),Z6759,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2744 u54 54) u61 61),Z3830⟩,⟨⟨Z777,(R Z5241 u114 114),Z777,Z777⟩,⟨Z1637,Z6934,Z1637,Z1637⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4100 u78 78) u114 114)⟩,⟨⟨Z1044,(R Z5474 u112 112),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R Z7161 u74 74) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3372,(R (R Z4486 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4594 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1056,(R Z5482 u114 114),Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z7191,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3384⟩,⟨⟨(R u7 Z316 7),(R Z4833 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R (R Z5696 u100 100) u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u127 Z2444 127),(R Z7477 u116 116),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3606⟩,⟨⟨(R Z541 u76 76),(R Z4977 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u84 Z1435 84),Z6780,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2764,Z3841⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5279 u114 114),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1649,(R Z6944 u116 116),Z1649,Z1649⟩,(R u57 Z3032 57),(R Z4107 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4663 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R (R Z5525 u100 100) u112 112),Z1103,Z1103⟩,⟨(R u102 Z2072 102),(R Z7236 u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3434⟩,⟨⟨(R u71 Z333 71),(R (R Z4887 u76 76) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),(R Z5826 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7616 u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3651⟩,⟨⟨Z638,(R (R Z4999 u78 78) u100 100),Z638,Z638⟩,⟨Z1487,Z6822,Z1487,Z1487⟩,Z2848,(R (R Z3975 u76 76) u78 78)⟩,⟨⟨(R u65 Z849 65),Z5319,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z6985,Z1790,Z1790⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4266 u100 100)⟩⟩,⟨⟨⟨Z156,(R (R Z4736 u76 76) u78 78),Z156,Z156⟩,⟨(R u7 Z1132 7),(R Z5590 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2224 108),Z7314,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3503⟩,⟨⟨(R u71 Z366 71),(R Z4932 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1336 u122 122),(R Z6713 u74 74),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2656,(R Z7749 u28 28),Z2656,Z2656⟩,Z3735⟩,⟨⟨(R Z673 u30 30),(R (R Z5040 u78 78) u112 112),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1558,(R Z6885 u74 74),Z1558,Z1558⟩,Z2874,(R Z4030 u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5390 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1894 u38 38),(R Z7050 u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 (R Z3259 u125 125) 127),(R Z4347 u114 114)⟩⟩,⟨⟨⟨Z247,(R Z4779 u76 76),Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5636 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z7428,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3550⟩,⟨⟨Z452,(R Z4952 u78 78),Z452,Z452⟩,⟨Z1384,(R Z6743 u74 74),Z1384,Z1384⟩,Z2677,Z3805⟩,⟨⟨(R u71 Z742 71),(R Z5215 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1595 127),Z6905,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2928,(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u84 Z1004 84),Z5423,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,(R Z7084 u74 74),Z1977,Z1977⟩,Z3333,(R Z4422 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4610,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,(R (R Z5488 u112 112) u114 114),Z1070,Z1070⟩,⟨(R u71 Z2023 71),Z7197,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3390⟩,⟨⟨(R u71 Z320 71),(R (R Z4841 u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R Z5789 u112 112),Z1224,Z1224⟩,⟨Z2463,(R Z7488 u116 116),Z2463,Z2463⟩,Z3613⟩,⟨⟨Z547,(R (R Z4984 u78 78) u112 112),Z547,Z547⟩,⟨Z1458,Z6784,Z1458,Z1458⟩,(R Z2770 u125 125),Z3860⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5287,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1654,Z6953,Z1654,Z1654⟩,(R u121 Z3046 121),(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4674 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R Z5530 u100 100),Z1109,Z1109⟩,⟨(R u57 Z2099 57),(R Z7263 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3445⟩,⟨⟨(R u7 Z337 7),(R (R Z4892 u76 76) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R (R Z5839 u112 112) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z7641 u116 116),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R Z647 u78 78),(R Z5024 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1498 u125 125),(R Z6841 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2852,(R Z3994 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5332,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6998 u28 28),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u126 Z3203 126),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4742 u76 76) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5595 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2235,(R Z7381 u116 116),Z2235,Z2235⟩,Z3519⟩,⟨⟨(R u71 Z370 71),(R Z4937 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1340 u74 74) u122 122),Z6717,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R Z2660 u116 116),Z7777,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3762⟩,⟨⟨(R u7 Z713 7),(R (R Z5045 u78 78) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1577 u63 63),(R Z6889 u74 74),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2888,(R Z4054 u78 78)⟩,⟨⟨Z943,(R (R Z5397 u112 112) u114 114),Z943,Z943⟩,⟨(R u102 Z1900 102),(R Z7061 u74 74),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 (R u126 Z3291 126) 127),(R Z4374 u100 100)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4804 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1182,Z5644,Z1182,Z1182⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7442 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3566⟩,⟨⟨Z499,(R (R Z4959 u78 78) u112 112),Z499,Z499⟩,⟨Z1389,Z6749,Z1389,Z1389⟩,Z2719,Z3822⟩,⟨⟨(R u71 Z749 71),Z5227,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z6915 u116 116),Z1606,Z1606⟩,(R u57 Z2941 57),(R Z4092 u78 78)⟩,⟨⟨(R u84 Z1017 84),Z5435,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),(R Z7112 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3341,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4628 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R Z5492 u112 112),Z1076,Z1076⟩,⟨Z2036,Z7203,Z2036,Z2036⟩,Z3417⟩,⟨⟨(R u71 Z325 71),(R Z4873 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R Z5797 u112 112),Z1228,Z1228⟩,⟨(R u57 Z2509 57),(R Z7510 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3617⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4988 u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6790,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2807 126),Z3864⟩,⟨⟨(R u1 Z817 1),(R Z5293 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z6971,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 (R u121 Z3056 121) 127),Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4684 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,Z5561,Z1121,Z1121⟩,⟨Z2206,Z7277,Z2206,Z2206⟩,Z3452⟩,⟨⟨(R u7 Z342 7),(R Z4901 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R Z5848 u112 112),Z1288,Z1288⟩,⟨Z2623,Z7673,Z2623,Z2623⟩,Z3670⟩,⟨⟨Z653,(R Z5031 u78 78),Z653,Z653⟩,⟨(R u126 Z1535 126),Z6851,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u127 Z2859 127),(R Z4014 u76 76)⟩,⟨⟨Z882,Z5344,Z882,Z882⟩,⟨Z1825,Z7021,Z1825,Z1825⟩,(R u127 Z3245 127),Z4302⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4746 u76 76) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5625 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R Z7409 u116 116),Z2295,Z2295⟩,Z3528⟩,⟨⟨(R u1 Z392 1),(R Z4943 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z6731 u74 74),Z1358,Z1358⟩,⟨(R Z2664 u116 116),(R Z7821 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3778⟩,⟨⟨(R u7 Z720 7),(R Z5054 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1583 127),(R Z6894 u74 74),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2904 u54 54) u64 64),(R Z4062 u78 78)⟩,⟨⟨(R u84 Z952 84),(R Z5401 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z7071 u74 74),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,(R u126 Z3303 126),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4814 u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R (R Z5680 u100 100) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2412,(R (R Z7451 u28 28) u116 116),Z2412,Z2412⟩,Z3572⟩,⟨⟨Z512,(R Z4963 u78 78),Z512,Z512⟩,⟨Z1393,(R Z6754 u28 28),Z1393,Z1393⟩,(R (R Z2740 u54 54) u61 61),Z3827⟩,⟨⟨Z771,(R Z5235 u100 100),Z771,Z771⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6925,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2955 121),(R (R Z4097 u78 78) u114 114)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5451 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),(R (R (R Z7135 u28 28) u74 74) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4652 u112 112) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z5500,Z1088,Z1088⟩,⟨(R Z2052 u38 38),(R Z7225 u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3427⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4883 u76 76) u112 112) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R Z5818 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2544 121),Z7547,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩,⟨⟨Z620,(R (R (R Z4995 u78 78) u100 100) u112 112),Z620,Z620⟩,⟨Z1479,(R Z6804 u116 116),Z1479,Z1479⟩,Z2825,Z3881⟩,⟨⟨(R u65 Z840 65),(R Z5298 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6976,Z1773,Z1773⟩,(R u121 Z3060 121),Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R Z5570 u112 112),Z1126,Z1126⟩,⟨(R Z2213 u44 44),Z7295,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3489⟩,⟨⟨(R u71 Z362 71),(R (R Z4925 u78 78) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5857 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2635,(R Z7716 u116 116),Z2635,Z2635⟩,Z3696⟩,⟨⟨(R u46 Z659 46),(R (R (R Z5036 u78 78) u112 112) u114 114),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1547 u78 78),(R Z6867 u116 116),(R Z1547 u78 78),(R Z1547 u78 78)⟩,(R u127 Z2865 127),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u84 Z901 84),(R Z5361 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1842 u34 34) u44 44),(R Z7042 u74 74),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,(R u127 Z3255 127),Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4771 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5632 u112 112) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,Z7418,Z2336,Z2336⟩,Z3545⟩,⟨⟨(R u65 Z430 65),(R Z4947 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z6737 u74 74),Z1372,Z1372⟩,⟨Z2669,(R Z7846 u116 116),Z2669,Z2669⟩,Z3784⟩,⟨⟨(R u71 Z733 71),Z5203,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1590,(R (R Z6899 u74 74) u116 116),Z1590,Z1590⟩,Z2924,(R Z4067 u78 78)⟩,⟨⟨(R u84 Z998 84),Z5410,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z7077 u74 74),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,Z3321,Z4410⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z4826 u76 76) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1209 84),(R (R Z5690 u100 100) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u127 Z2439 127),Z7469,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3589⟩,⟨⟨Z519,(R (R Z4972 u78 78) u112 112),Z519,Z519⟩,⟨Z1427,Z6761,Z1427,Z1427⟩,Z2748,Z3832⟩,⟨⟨Z778,Z5245,Z778,Z778⟩,⟨Z1638,(R Z6936 u28 28),Z1638,Z1638⟩,Z3018,(R Z4102 u78 78)⟩,⟨⟨Z1046,(R Z5475 u114 114),Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R (R Z7165 u74 74) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3373,(R (R Z4488 u100 100) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4598 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1058,Z5483,Z1058,Z1058⟩,⟨(R u71 Z2019 71),(R Z7192 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3385⟩,⟨⟨(R u7 Z317 7),(R Z4834 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),(R Z5699 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u127 Z2446 127),(R Z7481 u116 116),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3609⟩,⟨⟨(R Z543 u76 76),(R (R Z4979 u78 78) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u84 Z1438 84),Z6781,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2766 u125 125),Z3854⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5282,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1650,Z6947,Z1650,Z1650⟩,(R u57 Z3033 57),(R Z4111 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4664 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1104,(R (R Z5526 u100 100) u114 114),Z1104,Z1104⟩,⟨(R (R Z2081 u100 100) u112 112),Z7241,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3437⟩,⟨⟨Z334,(R (R Z4889 u76 76) u114 114),Z334,Z334⟩,⟨(R u121 Z1270 121),Z5828,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7625 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3656⟩,⟨⟨Z641,(R (R Z5000 u78 78) u100 100),Z641,Z641⟩,⟨(R Z1495 u125 125),Z6823,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2849 u63 63),(R Z3984 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5320 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z6990 u116 116),Z1791,Z1791⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4278⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4737 u76 76) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R (R Z5591 u100 100) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2225 108),Z7337,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3505⟩,⟨⟨(R u71 Z367 71),(R Z4933 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1337 u74 74) u122 122),Z6714,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2657,(R (R Z7752 u28 28) u116 116),Z2657,Z2657⟩,Z3754⟩,⟨⟨Z705,(R (R Z5042 u78 78) u114 114),Z705,Z705⟩,⟨Z1559,(R Z6886 u74 74),Z1559,Z1559⟩,Z2878,(R Z4038 u76 76)⟩,⟨⟨(R Z940 u20 20),Z5392,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1895 u38 38),(R (R Z7051 u74 74) u116 116),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u127 (R Z3260 u125 125) 127),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4781 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1172 71),(R Z5639 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7432 u116 116),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3551⟩,⟨⟨Z454,(R (R Z4954 u78 78) u100 100),Z454,Z454⟩,⟨Z1385,(R Z6745 u74 74),Z1385,Z1385⟩,Z2678,Z3806⟩,⟨⟨(R u71 Z745 71),(R Z5216 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1597 127),Z6906,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2929 u116 116),(R Z4087 u78 78)⟩,⟨⟨(R u84 Z1007 84),(R Z5424 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1981 7),(R (R Z7093 u74 74) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3335,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4621 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1072,(R Z5489 u112 112),Z1072,Z1072⟩,⟨Z2024,Z7199,Z2024,Z2024⟩,Z3412⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),Z5791,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2469 46),Z7503,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩,⟨⟨Z548,(R (R Z4985 u78 78) u114 114),Z548,Z548⟩,⟨Z1461,Z6786,Z1461,Z1461⟩,(R Z2771 u125 125),Z3861⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z5289,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1655,(R Z6957 u116 116),Z1655,Z1655⟩,(R u121 Z3047 121),(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4679 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,(R Z5552 u112 112),Z1110,Z1110⟩,⟨Z2189,Z7273,Z2189,Z2189⟩,Z3446⟩,⟨⟨(R u7 Z339 7),(R Z4894 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R Z5840 u112 112) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2613,Z7667,Z2613,Z2613⟩,Z3665⟩,⟨⟨(R Z649 u78 78),(R Z5026 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1499 u125 125),(R Z6843 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u127 Z2853 127),(R Z3996 u76 76)⟩,⟨⟨Z859,(R Z5333 u112 112),Z859,Z859⟩,⟨(R (R Z1815 u97 97) u100 100),Z7016,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u126 Z3208 126),(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4743 u76 76) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),(R Z5596 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2241 u105 105),Z7398,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3521⟩,⟨⟨Z386,(R Z4938 u78 78),Z386,Z386⟩,⟨Z1341,Z6719,Z1341,Z1341⟩,⟨(R Z2661 u116 116),(R Z7780 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3763⟩,⟨⟨(R u7 Z714 7),(R Z5048 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1578 u63 63),(R Z6890 u74 74),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2897,(R Z4055 u78 78)⟩,⟨⟨(R u84 Z945 84),(R Z5398 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1905 102),(R Z7062 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 (R u126 Z3292 126) 127),Z4387⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z4806 u76 76) u112 112),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1191,(R Z5672 u100 100),Z1191,Z1191⟩,⟨Z2401,Z7443,Z2401,Z2401⟩,Z3568⟩,⟨⟨Z500,(R (R Z4960 u78 78) u114 114),Z500,Z500⟩,⟨Z1390,Z6751,Z1390,Z1390⟩,Z2731,Z3823⟩,⟨⟨(R u71 Z751 71),(R Z5228 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,Z6918,Z1614,Z1614⟩,(R u57 Z2946 57),(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5446 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1990 7),(R (R Z7116 u74 74) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R Z5494 u114 114),Z1077,Z1077⟩,⟨Z2047,Z7204,Z2047,Z2047⟩,Z3422⟩,⟨⟨(R u71 Z326 71),(R (R Z4876 u76 76) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,(R Z5799 u112 112),Z1232,Z1232⟩,⟨(R u57 Z2512 57),Z7513,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩,⟨⟨Z599,(R Z4989 u78 78),Z599,Z599⟩,⟨(R Z1473 u61 61),(R Z6791 u116 116),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u126 (R u102 Z2812 102) 126),Z3866⟩,⟨⟨(R u1 Z823 1),(R Z5294 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),(R Z6972 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u127 (R u121 Z3057 121) 127),(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4686 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R (R Z5566 u112 112) u114 114),Z1123,Z1123⟩,⟨Z2207,(R Z7285 u116 116),Z2207,Z2207⟩,Z3454⟩,⟨⟨(R u7 Z343 7),(R Z4921 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,(R Z5850 u112 112),Z1296,Z1296⟩,⟨Z2629,(R Z7691 u28 28),Z2629,Z2629⟩,Z3689⟩,⟨⟨Z654,(R Z5032 u78 78),Z654,Z654⟩,⟨(R u126 Z1539 126),(R Z6854 u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u127 Z2860 127),(R Z4018 u76 76)⟩,⟨⟨Z884,(R Z5345 u112 112),Z884,Z884⟩,⟨Z1828,(R Z7025 u116 116),Z1828,Z1828⟩,(R u127 Z3246 127),Z4314⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4747 u76 76) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z5627,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2304 46),Z7411,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3530⟩,⟨⟨(R u1 Z398 1),(R Z4944 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z6732 u74 74),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2665,(R Z7825 u116 116),Z2665,Z2665⟩,Z3780⟩,⟨⟨(R u7 Z722 7),Z5200,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1586 127),(R Z6895 u74 74),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2912,(R Z4063 u78 78)⟩,⟨⟨Z958,(R Z5403 u114 114),Z958,Z958⟩,⟨(R u102 Z1953 102),(R (R Z7072 u28 28) u74 74),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u126 Z3305 126),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4818 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5687 u100 100) u112 112) u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2423,Z7454,Z2423,Z2423⟩,Z3574⟩,⟨⟨Z514,(R Z4964 u78 78),Z514,Z514⟩,⟨Z1421,Z6757,Z1421,Z1421⟩,(R (R Z2741 u54 54) u61 61),Z3828⟩,⟨⟨Z773,Z5239,Z773,Z773⟩,⟨Z1633,Z6927,Z1633,Z1633⟩,(R u121 Z2957 121),(R (R Z4098 u78 78) u114 114)⟩,⟨⟨Z1023,(R Z5452 u100 100),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z7153 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357,(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4654 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5514 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),Z7227,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3428⟩,⟨⟨(R u71 Z330 71),(R (R Z4884 u76 76) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),(R Z5819 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2548 121),(R Z7550 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨Z621,(R (R (R Z4996 u78 78) u100 100) u114 114),Z621,Z621⟩,⟨Z1481,Z6811,Z1481,Z1481⟩,Z2826,(R Z3895 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5300 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z6977,Z1779,Z1779⟩,Z3071,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4722,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R Z5574 u114 114),Z1127,Z1127⟩,⟨(R u108 Z2220 108),(R Z7297 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3498⟩,⟨⟨(R u71 Z363 71),(R Z4929 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5858 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2651,(R Z7721 u116 116),Z2651,Z2651⟩,Z3716⟩,⟨⟨Z663,(R (R Z5037 u78 78) u112 112),Z663,Z663⟩,⟨Z1553,(R Z6876 u116 116),Z1553,Z1553⟩,(R u127 Z2866 127),(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R (R Z915 u66 66) u114 114),Z5382,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z7043 u28 28) u74 74),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,(R u127 Z3256 127),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4776 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5633 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7420,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3546⟩,⟨⟨(R (R Z436 u74 74) u105 105),(R Z4948 u78 78),(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,⟨Z1373,(R (R Z6738 u28 28) u74 74),Z1373,Z1373⟩,Z2671,Z3786⟩,⟨⟨(R u71 Z736 71),Z5206,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,(R Z6900 u74 74),Z1591,Z1591⟩,(R Z2925 u116 116),(R Z4071 u78 78)⟩,⟨⟨(R u84 Z999 84),Z5413,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z7079 u74 74),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,Z3322,Z4411⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4829 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1212,(R (R Z5691 u100 100) u112 112),Z1212,Z1212⟩,⟨Z2440,Z7471,Z2440,Z2440⟩,Z3591⟩,⟨⟨Z535,(R (R Z4973 u78 78) u114 114),Z535,Z535⟩,⟨(R u84 Z1429 84),(R Z6762 u116 116),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2757,Z3833⟩,⟨⟨Z779,(R (R Z5251 u100 100) u112 112),Z779,Z779⟩,⟨Z1640,Z6937,Z1640,Z1640⟩,(R u57 Z3020 57),(R Z4103 u78 78)⟩,⟨⟨Z1049,Z5476,Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R (R Z7172 u74 74) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3375,(R (R Z4490 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4599 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1060,Z5484,Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z7193,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3386⟩,⟨⟨(R u71 Z318 71),(R Z4835 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),(R Z5700 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2449 u112 112),Z7482,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3611⟩,⟨⟨(R Z544 u76 76),(R Z4982 u78 78),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1443 u76 76),Z6782,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R Z2767 u125 125),Z3858⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),Z5283,(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1651,Z6950,Z1651,Z1651⟩,(R u57 Z3034 57),(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4666 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5528 u100 100),Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z7246 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3441⟩,⟨⟨(R u7 Z335 7),(R (R Z4890 u76 76) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z5835,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2584 u34 34) u58 58),Z7634,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3658⟩,⟨⟨Z644,(R Z5021 u78 78),Z644,Z644⟩,⟨(R Z1496 u125 125),Z6832,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2850 u63 63),(R Z3986 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5325,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1808,(R Z6994 u28 28),Z1808,Z1808⟩,(R (R Z3119 u116 116) u122 122),Z4279⟩⟩,⟨⟨⟨Z163,(R (R Z4738 u76 76) u78 78),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R Z5592 u100 100) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2232,(R Z7356 u28 28),Z2232,Z2232⟩,Z3506⟩,⟨⟨(R u71 Z368 71),(R Z4934 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1338 u74 74) u122 122),Z6715,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2658,(R (R Z7761 u28 28) u116 116),Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u7 Z707 7),(R (R Z5043 u78 78) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,(R Z6887 u74 74),Z1564,Z1564⟩,Z2884,(R Z4040 u76 76)⟩,⟨⟨(R Z941 u20 20),Z5394,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1897,(R Z7056 u74 74),Z1897,Z1897⟩,(R u127 (R Z3261 u125 125) 127),Z4350⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4782 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1174 71),(R Z5640 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7437,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3563⟩,⟨⟨(R Z462 u42 42),(R Z4957 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1387,(R (R Z6746 u74 74) u116 116),Z1387,Z1387⟩,Z2680,Z3809⟩,⟨⟨(R u71 Z746 71),Z5220,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1598 127),(R Z6907 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2930 u116 116),(R Z4090 u78 78)⟩,⟨⟨(R u84 Z1010 84),Z5429,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1984 7),(R (R Z7105 u74 74) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,(R Z4443 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4624 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1073,(R Z5490 u112 112),Z1073,Z1073⟩,⟨Z2030,(R Z7200 u116 116),Z2030,Z2030⟩,Z3413⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4843 u76 76) u100 100) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),Z5793,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7505,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3615⟩,⟨⟨Z551,(R Z4986 u78 78),Z551,Z551⟩,⟨(R (R Z1469 u30 30) u61 61),Z6787,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2800 126),Z3862⟩,⟨⟨Z811,Z5290,Z811,Z811⟩,⟨Z1657,Z6958,Z1657,Z1657⟩,(R u121 Z3048 121),Z4191⟩⟩,⟨⟨⟨Z88,(R Z4682 u114 114),Z88,Z88⟩,⟨Z1114,Z5556,Z1114,Z1114⟩,⟨Z2200,Z7275,Z2200,Z2200⟩,Z3447⟩,⟨⟨(R u7 Z340 7),(R Z4895 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z5841 u112 112) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2619,Z7668,Z2619,Z2619⟩,Z3666⟩,⟨⟨(R Z650 u78 78),(R (R Z5029 u78 78) u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1530 126),(R (R Z6846 u28 28) u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u127 Z2856 127),(R Z3998 u76 76)⟩,⟨⟨Z864,Z5338,Z864,Z864⟩,⟨(R Z1817 u97 97),Z7017,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4294⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z4744 u76 76) u78 78) u112 112),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R u7 Z1145 7),Z5617,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z7404,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3522⟩,⟨⟨Z387,(R Z4939 u78 78),Z387,Z387⟩,⟨Z1352,Z6720,Z1352,Z1352⟩,⟨(R Z2662 u116 116),(R Z7785 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5049 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u63 63),(R (R Z6891 u28 28) u74 74),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2899 u54 54) u64 64),(R Z4058 u78 78)⟩,⟨⟨(R u84 Z947 84),(R Z5399 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1911,(R Z7063 u74 74),Z1911,Z1911⟩,(R u127 (R u126 Z3294 126) 127),(R Z4393 u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4809 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1197,(R (R Z5673 u100 100) u112 112),Z1197,Z1197⟩,⟨Z2402,(R Z7446 u28 28),Z2402,Z2402⟩,Z3569⟩,⟨⟨Z503,(R Z4961 u78 78),Z503,Z503⟩,⟨Z1391,Z6752,Z1391,Z1391⟩,Z2735,Z3824⟩,⟨⟨Z769,Z5232,Z769,Z769⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6920,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2947 57),(R (R Z4095 u78 78) u112 112)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5447 u100 100) u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1992 7),(R (R Z7126 u74 74) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4649 u112 112) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z5496 u114 114),Z1079,Z1079⟩,⟨Z2048,(R Z7213 u116 116),Z2048,Z2048⟩,Z3424⟩,⟨⟨(R u71 Z327 71),(R Z4878 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R Z5804 u114 114),Z1235,Z1235⟩,⟨(R u57 Z2515 57),Z7515,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩,⟨⟨Z609,(R (R Z4993 u78 78) u100 100),Z609,Z609⟩,⟨Z1475,Z6794,Z1475,Z1475⟩,(R u126 Z2813 126),Z3868⟩,⟨⟨(R u1 Z825 1),(R Z5295 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1678 1),Z6973,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z3058 121),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4702,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1124,(R Z5567 u112 112),Z1124,Z1124⟩,⟨(R Z2210 u44 44),(R Z7290 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3471⟩,⟨⟨(R u7 Z344 7),(R Z4922 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5854 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2632,Z7698,Z2632,Z2632⟩,Z3691⟩,⟨⟨(R u46 Z656 46),(R Z5033 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1541 126),Z6864,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u127 Z2862 127),(R Z4019 u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5354 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,(R Z7038 u74 74),Z1837,Z1837⟩,(R u127 Z3247 127),Z4318⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4748 u76 76) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5628,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z7416,Z2310,Z2310⟩,Z3531⟩,⟨⟨(R u65 Z424 65),(R (R Z4945 u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z6733 u74 74),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2667,(R Z7830 u116 116),Z2667,Z2667⟩,Z3782⟩,⟨⟨(R u7 Z723 7),(R Z5201 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1588 127),(R Z6896 u74 74),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2914,(R Z4064 u78 78)⟩,⟨⟨Z969,(R Z5406 u114 114),Z969,Z969⟩,⟨(R u102 Z1954 102),(R Z7073 u74 74),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z3318,Z4402⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4819 u76 76) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),(R (R Z5688 u100 100) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2425 u63 63),(R Z7459 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3575⟩,⟨⟨Z515,(R (R Z4967 u78 78) u100 100),Z515,Z515⟩,⟨(R u84 Z1422 84),Z6758,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2743 u54 54) u61 61),Z3829⟩,⟨⟨Z774,(R Z5240 u112 112),Z774,Z774⟩,⟨Z1634,Z6933,Z1634,Z1634⟩,(R u121 Z2962 121),(R (R Z4099 u78 78) u114 114)⟩,⟨⟨Z1032,Z5473,Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R (R Z7156 u74 74) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3359,(R Z4484 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4655 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5515 u114 114),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2055,(R Z7228 u28 28),Z2055,Z2055⟩,Z3430⟩,⟨⟨(R u71 Z331 71),(R (R Z4885 u76 76) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5820 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2551 121),(R Z7559 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3647⟩,⟨⟨Z625,(R (R Z4997 u78 78) u100 100),Z625,Z625⟩,⟨Z1484,(R Z6816 u116 116),Z1484,Z1484⟩,Z2828,(R Z3947 u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z5301 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R Z6980 u116 116),Z1787,Z1787⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4734 u76 76) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R Z5575 u114 114),Z1128,Z1128⟩,⟨(R u108 Z2222 108),Z7300,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3500⟩,⟨⟨(R u71 Z364 71),(R (R Z4930 u78 78) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1316,(R Z5860 u114 114),Z1316,Z1316⟩,⟨Z2652,(R Z7725 u116 116),Z2652,Z2652⟩,Z3719⟩,⟨⟨(R u46 Z665 46),(R (R Z5038 u78 78) u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1554,(R Z6881 u116 116),Z1554,Z1554⟩,(R u127 Z2868 127),(R (R Z4024 u76 76) u112 112)⟩,⟨⟨Z917,(R Z5383 u112 112),Z917,Z917⟩,⟨Z1871,(R Z7046 u74 74),Z1871,Z1871⟩,(R u127 Z3257 127),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4777 u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5634 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7421 u116 116),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3547⟩,⟨⟨Z443,(R Z4949 u78 78),Z443,Z443⟩,⟨Z1375,(R Z6741 u74 74),Z1375,Z1375⟩,Z2672,Z3789⟩,⟨⟨(R u71 Z739 71),Z5213,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1592 127),Z6902,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2926 u116 116),(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R u84 Z1001 84),Z5415,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R (R Z7080 u74 74) u116 116),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,Z3326,Z4412⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4831 u76 76) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1215 84),(R (R Z5693 u100 100) u114 114),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u127 Z2441 127),(R Z7472 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3593⟩,⟨⟨Z538,(R Z4974 u78 78),Z538,Z538⟩,⟨(R u84 Z1431 84),Z6764,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2758,Z3835⟩,⟨⟨Z780,Z5277,Z780,Z780⟩,⟨Z1641,Z6939,Z1641,Z1641⟩,(R u57 Z3021 57),(R Z4104 u78 78)⟩,⟨⟨Z1053,Z5478,Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z7188,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3378,(R Z4494 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26600 ok26600)
