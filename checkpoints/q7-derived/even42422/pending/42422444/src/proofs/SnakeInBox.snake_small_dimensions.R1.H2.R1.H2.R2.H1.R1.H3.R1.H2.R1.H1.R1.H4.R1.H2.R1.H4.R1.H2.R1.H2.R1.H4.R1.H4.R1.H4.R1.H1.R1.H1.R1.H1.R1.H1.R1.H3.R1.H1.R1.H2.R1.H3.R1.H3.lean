import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s33567 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837769590141796376) (lf 891809487940616214) (lf 155653)) (node (lf 1450033) (lf 981879282807177260) (lf 1450033) (lf 1450033)) (node (lf 1126020867820241098) (lf 126450682921032) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277079) (lf 138000118300714) (lf 3277079) (lf 3277079))) (node (node (lf 3288473609) (lf 116558702215196) (lf 12348538912) (lf 3288473609)) (node (lf 11732417495893935570990) (lf 139650862661696) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029808136231) (lf 1053968763756265548) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 96760244649992) (lf 3440961) (lf 3440961))) (node (node (lf 121506572181645) (lf 8412697168098940895260) (lf 8781559997477323096102) (lf 121506572181645)) (node (lf 44535120453641) (lf 8633913996089433210934) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958097) (lf 134701180551176) (lf 1958097) (lf 1958097)) (node (lf 3359091) (lf 972891874627551240) (lf 3359091) (lf 3359091))) (node (node (lf 126456052375714) (lf 126450682921000) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916739) (lf 8634031091878768312378) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521802424) (lf 138000520839190) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1026920777309929483) (lf 101165002047508) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 1409359877) (lf 119852807815192) (lf 972888576092618774) (lf 1409359877)) (node (lf 12550824083) (lf 8412697176895033917484) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 128649974693960) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 134704671424600) (lf 3211553) (lf 3211553))) (node (node (lf 10182728842672787832836) (lf 8633895967397272535068) (lf 828753601907441700) (lf 10182728842672787832836)) (node (lf 4765294659) (lf 15435874380) (lf 4765294659) (lf 4765294659)) (node (lf 16711999717) (lf 9371954912317672259668) (lf 16711999717) (lf 16711999717)) (node (lf 3490125) (lf 4161011720) (lf 3490125) (lf 3490125))) (node (node (lf 10625756967207516209168) (lf 837764092583575592) (lf 972874282441359408) (lf 10625756967207516209168)) (node (lf 58829979607107) (lf 1008906378532192310) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 138004682096648) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441021) (lf 8781316788803793485836) (lf 3441021) (lf 3441021))) (node (node (lf 102815948431523) (lf 1144050653250650152) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002018649834406084) (lf 8634103149472806371386) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 16844832794) (lf 2056381) (lf 2056381)) (node (lf 1008926169741606923) (lf 101165002129428) (lf 1008926169741606923) (lf 1008926169741606923)))) (node (node (node (lf 581639) (lf 123151745466392) (lf 101166210138138) (lf 581639)) (node (lf 136902151184567) (lf 12214435894) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305041) (lf 1117019159478976584) (lf 15101305041) (lf 15101305041)) (node (lf 3457321) (lf 1103512763743715396) (lf 3457321) (lf 3457321))) (node (node (lf 18143619768341) (lf 85767007830044) (lf 1071957877390688292) (lf 18143619768341)) (node (lf 55531042054213) (lf 15704342614) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307900137643) (lf 8412724223781565628506) (lf 130307900137643) (lf 130307900137643)) (node (lf 3391835) (lf 882796790993436680) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 704552) (lf 936856486981271620) (lf 15235080355)) (node (lf 59928820162629) (lf 9371927874227233570870) (lf 59928820162629) (lf 59928820162629)) (node (lf 991349) (lf 137998105034764) (lf 991349) (lf 991349)) (node (lf 864776894657298443) (lf 1071933684510310412) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 59926403915789) (lf 7084369473998944649260) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769431) (lf 1008911876090331200) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162371) (lf 108859503460384) (lf 3162371) (lf 3162371)) (node (lf 1035913683047514136) (lf 936849887495585812) (lf 1035913683047514136) (lf 1035913683047514136)))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084880736284) (lf 747687700647411744) (lf 81000833945388945089052676)) (node (lf 137451571470506) (lf 123157785346106) (lf 137451571470506) (lf 137451571470506)) (node (lf 8634112179769926238370) (lf 136347495612492) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408183) (lf 891789696731021320) (lf 3408183) (lf 3408183))) (node (node (lf 50031738724379) (lf 1053928081825824796) (lf 101166210334758) (lf 50031738724379)) (node (lf 56630151028807) (lf 136354743648356) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941733) (lf 9372063010803357253738) (lf 1941733) (lf 1941733)) (node (lf 3457381) (lf 111063023042568) (lf 3457381) (lf 3457381))) (node (node (lf 1026915284114751620) (lf 105558217064488) (lf 972886377069330494) (lf 1026915284114751620)) (node (lf 53331750412365) (lf 1008908577555415098) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 1130496974890811412) (lf 7986667575) (lf 7986667575)) (node (lf 12482723851) (lf 7969741114352389636108) (lf 12482723851) (lf 12482723851))) (node (node (lf 130303739076749) (lf 8043645201829859950636) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007636) (lf 8412697187890150195264) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 1130514568150859812) (lf 3195149) (lf 3195149)) (node (lf 1026915279751708696) (lf 130849265942550) (lf 1026915279751708696) (lf 1026915279751708696))))) (node (node (node (node (lf 548883) (lf 864793387331960856) (lf 12348538902) (lf 548883)) (node (lf 91880723694654925561987088) (lf 1053936877918847020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869901) (lf 116554004594760) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 1103496269324222506) (lf 3522841) (lf 3522841))) (node (node (lf 5436219409) (lf 125354795368476) (lf 118759604551712) (lf 5436219409)) (node (lf 1581121) (lf 14630469704) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 1144050653250650188) (lf 16040911075) (lf 16040911075)) (node (lf 3547567) (lf 111055640641544) (lf 3547567) (lf 3547567))) (node (node (lf 120958896808076) (lf 9371927859933582409756) (lf 7969786166841337839658) (lf 120958896808076)) (node (lf 48933166948361) (lf 7822284278442500816950) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941681) (lf 138000520839176) (lf 1941681) (lf 1941681)) (node (lf 3375481) (lf 666609712812425228) (lf 3375481) (lf 3375481))) (node (node (lf 26940786647049) (lf 981901273039798312) (lf 26940786647049) (lf 26940786647049)) (node (lf 981901281160872082) (lf 1116994970223034426) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 16844832790) (lf 1007707) (lf 1007707)) (node (lf 981886979388424203) (lf 972858889278242836) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 2483134469) (lf 139646433034264) (lf 90162369658906) (lf 2483134469)) (node (lf 34638307581975) (lf 8634085127377715462188) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843419) (lf 1026940568519524424) (lf 1843419) (lf 1843419)) (node (lf 3326241) (lf 138001997414462) (lf 3326241) (lf 3326241))) (node (node (lf 117108525670533) (lf 837755297698627612) (lf 7453250307880231714852) (lf 117108525670533)) (node (lf 14161584323) (lf 14227783764) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 9150639019429028773972) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 118753161641992) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 1008900880973791272) (lf 7969885249331675054128) (lf 2617548835)) (node (lf 14631395522) (lf 954863182332723254) (lf 14631395522) (lf 14631395522)) (node (lf 2007219) (lf 134699569856524) (lf 2007219) (lf 2007219)) (node (lf 3359103) (lf 101164465176588) (lf 3359103) (lf 3359103))) (node (node (lf 102266125508770) (lf 11543314476) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002018649834291348) (lf 9371999934020294885434) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 138002668584986) (lf 1941725) (lf 1941725)) (node (lf 1117015860944044043) (lf 936830091722489876) (lf 1117015860944044043) (lf 1117015860944044043)))) (node (node (node (lf 40134926082057) (lf 1035951066443415576) (lf 891809487940616218) (lf 40134926082057)) (node (lf 16644513974) (lf 123157516910646) (lf 16644513974) (lf 16644513974)) (node (lf 6913040483) (lf 1144050653250650184) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 1130534361642156102) (lf 3244331) (lf 3244331))) (node (node (lf 48930482233367) (lf 1008892084880998428) (lf 7969885242734605287460) (lf 48930482233367)) (node (lf 97926681115943860034904068) (lf 125358956118106) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9224444023324234301610) (lf 8634112174264247173210) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539291) (lf 792726996127137800) (lf 3539291) (lf 3539291))) (node (node (lf 1351717) (lf 15435874344) (lf 972886383511928902) (lf 1351717)) (node (lf 100344827885064449117683724) (lf 9371981917422762115126) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2007269) (lf 1130512367516958732) (lf 2007269) (lf 2007269)) (node (lf 85767678558219) (lf 76969974956044) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 11068532857727317475340) (lf 7084387488397454164012) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426882073) (lf 1116998268757835840) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 138002668584992) (lf 3318163) (lf 3318163)) (node (lf 102258474024984) (lf 7969876226739257507860) (lf 102258474024984) (lf 102258474024984)))) (node (node (node (lf 10470137988) (lf 1144000075715117084) (lf 891802890870751264) (lf 10470137988)) (node (lf 12685107373) (lf 136351925076026) (lf 12685107373) (lf 12685107373)) (node (lf 13134604253569890156580) (lf 1035947767908483148) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391803) (lf 81365605449736) (lf 3391803) (lf 3391803))) (node (node (lf 10404369013426299748362) (lf 8043735265026314502172) (lf 936849888703545382) (lf 10404369013426299748362)) (node (lf 56630687948871) (lf 139653412798566) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 137999850315814) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408231) (lf 107756703432712) (lf 3408231) (lf 3408231))) (node (node (lf 56628003282983) (lf 5100863528) (lf 1071975465952673854) (lf 56628003282983)) (node (lf 101553310987325458780586000) (lf 954865381221695546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 1103489670777962516) (lf 17114783975) (lf 17114783975)) (node (lf 14227767307) (lf 7453277316283856453644) (lf 14227767307) (lf 14227767307))) (node (node (lf 8707709976289488486540) (lf 8633941012189639344172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16644833497) (lf 8486511185782886891584) (lf 16644833497) (lf 16644833497)) (node (lf 3326221) (lf 1130496976098770982) (lf 3326221) (lf 3326221)) (node (lf 12885426200) (lf 101166075904022) (lf 12885426200) (lf 12885426200))))) (node (node (node (node (lf 1335429) (lf 105558888153112) (lf 118759604551702) (lf 1335429)) (node (lf 12953460909) (lf 8412670155297269645356) (lf 12953460909) (lf 12953460909)) (node (lf 6510321693) (lf 1035944469373550664) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 1130512369932877872) (lf 3277083) (lf 3277083))) (node (node (lf 1812127763) (lf 139648446742556) (lf 972885277557686304) (lf 1812127763)) (node (lf 175926222913568) (lf 15704342600) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040911047) (lf 1117009263874195540) (lf 16040911047) (lf 16040911047)) (node (lf 3408201) (lf 12348243976) (lf 3408201) (lf 3408201))) (node (node (lf 53328528777241) (lf 9150593952646429409308) (lf 7969885246033140170794) (lf 53328528777241)) (node (lf 12101460473106039095304) (lf 8633941017687197483062) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1007735) (lf 134703328296968) (lf 1007735) (lf 1007735)) (node (lf 3473785) (lf 6493920523659648335884) (lf 3473785) (lf 3473785))) (node (node (lf 1333091880732491784) (lf 136347495612456) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 102762974726248130400632852) (lf 8634058113476532584506) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056411) (lf 138003205521430) (lf 2056411) (lf 2056411)) (node (lf 119852807847947) (lf 101165002080276) (lf 119852807847947) (lf 119852807847947)))) (node (node (node (lf 13221601413) (lf 125351037075480) (lf 108856349032474) (lf 13221601413)) (node (lf 11437512780695877238806) (lf 8634112148975479734316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 1026943867054456904) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 138002668585022) (lf 3162407) (lf 3162407))) (node (node (lf 116558232961156) (lf 864776895462899740) (lf 7305703376888051138596) (lf 116558232961156)) (node (lf 15235342531) (lf 126458065109076) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 1117012562409111638) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473749) (lf 792723697592205320) (lf 3473749) (lf 3473749))) (node (node (lf 3422904355) (lf 1116987273641295912) (lf 8781623053369664536624) (lf 3422904355)) (node (lf 44535388921925) (lf 9150539923744552026166) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 137998104789004) (lf 2023603) (lf 2023603)) (node (lf 3473791) (lf 747674506507796492) (lf 3473791) (lf 3473791))) (node (node (lf 128655344099490) (lf 119858310889516) (lf 128655344099490) (lf 128655344099490)) (node (lf 12618104419557713788950) (lf 105558888218688) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2089087) (lf 137999849668640) (lf 2089087) (lf 2089087)) (node (lf 85764591550488) (lf 828753600833699860) (lf 85764591550488) (lf 85764591550488)))) (node (node (node (lf 79791760605869320014209030) (lf 774704900767809564) (lf 111055640969242) (lf 79791760605869320014209030)) (node (lf 34638576115739) (lf 136351656640566) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504023779) (lf 1035944469373550668) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 1130534362313244752) (lf 3457325) (lf 3457325))) (node (node (lf 48929945329673) (lf 1116978477548503068) (lf 828755801064947750) (lf 48929945329673)) (node (lf 116561454579844) (lf 139652607492186) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742797) (lf 9371972933313251541088) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 101166881308680) (lf 3408225) (lf 3408225))) (node (node (lf 10773096719422698307588) (lf 837769590141796392) (lf 1071967774337515594) (lf 10773096719422698307588)) (node (lf 5436465227) (lf 7822284280641524072506) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 1130517865075179532) (lf 8121147495) (lf 8121147495)) (node (lf 327691) (lf 972854491231813644) (lf 327691) (lf 327691))) (node (node (lf 97318390292621) (lf 8043618180232095678508) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 8486457142587358347328) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 1130494776941264932) (lf 3383707) (lf 3383707)) (node (lf 123151745089560) (lf 108856348983318) (lf 123151745089560) (lf 123151745089560)))) (node (node (node (lf 385041) (lf 7822194192156302082076) (lf 909818389160312864) (lf 385041)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 15369789605) (lf 1026943867054456908) (lf 15369789605) (lf 15369789605)) (node (lf 3522875) (lf 891794094777597960) (lf 3522875) (lf 3522875))) (node (node (lf 51129505521691) (lf 8634031075386093895708) (lf 909818389160509478) (lf 51129505521691)) (node (lf 15436669122) (lf 7084387493895012302902) (lf 15436669122) (lf 15436669122)) (node (lf 69826438291503) (lf 138002668888144) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391851) (lf 118753161887752) (lf 3391851) (lf 3391851))) (node (node (lf 88859811084653856798556166) (lf 125351037042728) (lf 8781560015069509140550) (lf 88859811084653856798556166)) (node (lf 1835217) (lf 1035930175722324026) (lf 1835217) (lf 1835217)) (node (lf 2039929) (lf 1103496267847827476) (lf 2039929) (lf 2039929)) (node (lf 15033171979) (lf 909828289194442764) (lf 15033171979) (lf 15033171979))) (node (node (lf 3288719399) (lf 94563771940908) (lf 3288719399) (lf 3288719399)) (node (lf 50033349713947) (lf 9371981922920320254016) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 137999849865254) (lf 3260687) (lf 3260687)) (node (lf 704536) (lf 792724797103849494) (lf 704536) (lf 704536))))) (node (node (node (node (lf 1597603) (lf 1144019866924613656) (lf 972885277557686294) (lf 1597603)) (node (lf 12550856883) (lf 1035922479141011500) (lf 12550856883) (lf 12550856883)) (node (lf 105180088500219139439820828) (lf 119852807929928) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3440925) (lf 16443179070) (lf 3440925) (lf 3440925))) (node (node (lf 14161191059) (lf 819740899189112860) (lf 936859778536783904) (lf 14161191059)) (node (lf 12953551024) (lf 704588) (lf 12953551024) (lf 12953551024)) (node (lf 15503777959) (lf 8412724220483030745172) (lf 15503777959) (lf 15503777959)) (node (lf 3195211) (lf 90162369658888) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293657) (lf 9371999917527620468764) (lf 891813893100847152) (lf 53330676293657)) (node (lf 58829174317131) (lf 1116992771199664182) (lf 58829174317131) (lf 58829174317131)) (node (lf 1007699) (lf 134704133701640) (lf 1007699) (lf 1007699)) (node (lf 3219847) (lf 7305577262904345001996) (lf 3219847) (lf 3219847))) (node (node (lf 90067113590792198824411146) (lf 1144034160575987752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112149942421) (lf 8486511182484352008250) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 137999849668634) (lf 893021) (lf 893021)) (node (lf 139646433067019) (lf 936830091722440724) (lf 139646433067019) (lf 139646433067019)))) (node (node (node (lf 882795696851353733) (lf 1008922871206674456) (lf 101166075904026) (lf 882795696851353733)) (node (lf 1107986675685277862) (lf 9372062976718496792620) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1585320401323098144) (lf 1144037459110920264) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309863) (lf 1103490773510832196) (lf 3309863) (lf 3309863))) (node (node (lf 10256632912558071889926) (lf 8486367050803601473564) (lf 891813892295540772) (lf 10256632912558071889926)) (node (lf 1613893) (lf 14630469718) (lf 1613893) (lf 1613893)) (node (lf 109412288176133265261609034) (lf 1117019159478976598) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424599) (lf 936838887815544840) (lf 3424599) (lf 3424599))) (node (node (lf 12013838499) (lf 12885426216) (lf 114361557975102) (lf 12013838499)) (node (lf 59928551710789) (lf 1035927976699150390) (lf 59928551710789) (lf 59928551710789)) (node (lf 1859795) (lf 1130496974353940492) (lf 1859795) (lf 1859795)) (node (lf 94560952975371) (lf 891789696731136012) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 59926672416811) (lf 128654404042796) (lf 59926672416811) (lf 59926672416811)) (node (lf 48934106603593) (lf 1116998268757803072) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884832141374) (lf 12349038624) (lf 1720444884832141374) (lf 1720444884832141374)) (node (lf 85766739034136) (lf 7969786154746709934100) (lf 85766739034136) (lf 85766739034136)))) (node (node (node (lf 614411) (lf 85766739132444) (lf 909835981346619418) (lf 614411)) (node (lf 11585104751532957909018) (lf 12482871354) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772475619) (lf 119852807929932) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 738667307118723080) (lf 3244337) (lf 3244337))) (node (node (lf 10330573015638421454856) (lf 981870486714155036) (lf 828759099599880230) (lf 10330573015638421454856)) (node (lf 125358554259588) (lf 136354475212896) (lf 125358554259588) (lf 125358554259588)) (node (lf 7315497005) (lf 9372063005305799114848) (lf 7315497005) (lf 7315497005)) (node (lf 3539297) (lf 972874282441244680) (lf 3539297) (lf 3539297))) (node (node (lf 125905692565637) (lf 1144014369366392872) (lf 909834881834975294) (lf 125905692565637)) (node (lf 7449731147) (lf 8633941019886220738618) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 137998641610772) (lf 8523800663) (lf 8523800663)) (node (lf 1008900880973791243) (lf 8781388846397831544844) (lf 1008900880973791243) (lf 1008900880973791243))) (node (node (lf 130303739125901) (lf 9371783753541599313964) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287234073) (lf 1008911876090413120) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 137999715647524) (lf 3260681) (lf 3260681)) (node (lf 11543085080) (lf 12348293142) (lf 11543085080) (lf 11543085080)))) (node (node (node (lf 2214731789) (lf 102265050841116) (lf 972870983906312224) (lf 2214731789)) (node (lf 69823350956091) (lf 125357211287616) (lf 69823350956091) (lf 69823350956091)) (node (lf 130307497435301) (lf 1144037459110920268) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309887) (lf 1745010696) (lf 3309887) (lf 3309887))) (node (node (lf 51129505521677) (lf 1026906483659030556) (lf 7969885243834116915238) (lf 51129505521677)) (node (lf 44535120453701) (lf 837769592020877366) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718443) (lf 137998641561608) (lf 17114718443) (lf 17114718443)) (node (lf 3285391) (lf 936857579513495560) (lf 3285391) (lf 3285391))) (node (node (lf 12215181474) (lf 116553870311464) (lf 8781623070961850581072) (lf 12215181474)) (node (lf 5704933395) (lf 8043735281518988918842) (lf 5704933395) (lf 5704933395)) (node (lf 206716307144792) (lf 16844587030) (lf 206716307144792) (lf 206716307144792)) (node (lf 15704342539) (lf 936825693676224524) (lf 15704342539) (lf 15704342539))) (node (node (lf 7449468971) (lf 1116987273641525292) (lf 7449468971) (lf 7449468971)) (node (lf 104576584816600607743361050) (lf 5771984968) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 1103496269055787046) (lf 3227925) (lf 3227925)) (node (lf 15435874328) (lf 792726996127137814) (lf 15435874328) (lf 15435874328)))))) (node (node (node (node (node (lf 286725) (lf 864791188308672536) (lf 909823886718533654) (lf 286725)) (node (lf 35737416622121) (lf 1008900880974053420) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810525) (lf 128649974612040) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 1103489672254357546) (lf 3293463) (lf 3293463))) (node (node (lf 5435957257) (lf 10469687324) (lf 107764488110112) (lf 5435957257)) (node (lf 11732696719620923932718) (lf 622664) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 13208400242012121219142) (lf 1144040757645852748) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473729) (lf 12348211208) (lf 3473729) (lf 3473729))) (node (node (lf 103364630315148) (lf 8486484144393913319452) (lf 7969930279830390702118) (lf 103364630315148)) (node (lf 48933166964745) (lf 9371783759039157452854) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958065) (lf 137999715434504) (lf 1958065) (lf 1958065)) (node (lf 3391859) (lf 1071975465952673800) (lf 3391859) (lf 3391859))) (node (node (lf 26940786663461) (lf 128649974612008) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 9150539925943575281722) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 16443179030) (lf 2056315) (lf 2056315)) (node (lf 102259413696523) (lf 891794094777614356) (lf 102259413696523) (lf 102259413696523)))) (node (node (node (lf 2483101701) (lf 123151745351704) (lf 1071967769371164694) (lf 2483101701)) (node (lf 837769598262853778) (lf 8634058105779951190060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101304989) (lf 136347495612488) (lf 15101304989) (lf 15101304989)) (node (lf 3244321) (lf 118759604838488) (lf 3244321) (lf 3244321))) (node (node (lf 83418980732527781374738436) (lf 9371765730346996776988) (lf 7305658340891777351716) (lf 83418980732527781374738436)) (node (lf 5033730115) (lf 15704342604) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 9150611997831264501844) (lf 2040039) (lf 2040039)) (node (lf 3178833) (lf 108856349032456) (lf 3178833) (lf 3178833))) (node (node (lf 10625756967207516176400) (lf 864785690750451752) (lf 7305793455477668479024) (lf 10625756967207516176400)) (node (lf 99740291179273090748661770) (lf 1035927976699068470) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 1103463281961631756) (lf 2023669) (lf 2023669)) (node (lf 3473789) (lf 738667307118805004) (lf 3473789) (lf 3473789))) (node (node (lf 129204227498147) (lf 100067101294636) (lf 129204227498147) (lf 129204227498147)) (node (lf 9003002018649834406036) (lf 8634112156672061128762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 138001863180314) (lf 2007277) (lf 2007277)) (node (lf 1026940568519524363) (lf 81368021467156) (lf 1026940568519524363) (lf 1026940568519524363)))) (node (node (node (lf 22541666230281) (lf 136347495612440) (lf 909818389160312858) (lf 22541666230281)) (node (lf 12886417590) (lf 116560447045686) (lf 12886417590) (lf 12886417590)) (node (lf 15101272273) (lf 1144040757645852744) (lf 15101272273) (lf 15101272273)) (node (lf 3522857) (lf 1130514570432561222) (lf 3522857) (lf 3522857))) (node (node (lf 13745439023113) (lf 954848888547246108) (lf 909817289648881700) (lf 13745439023113)) (node (lf 46734143692805) (lf 16643981398) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407411765419) (lf 9371954915616207143002) (lf 131407411765419) (lf 131407411765419)) (node (lf 3440987) (lf 891803990382395400) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 14630469672) (lf 972885284000301124) (lf 12013887651)) (node (lf 44535388872717) (lf 8486511180285328752694) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 1103489670241091596) (lf 958565) (lf 958565)) (node (lf 85766739034119) (lf 738667307118886924) (lf 85766739034119) (lf 85766739034119))) (node (node (lf 11068262641749675245580) (lf 819749695013699628) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332287348761) (lf 1026926274868248640) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 138001997414432) (lf 3195139) (lf 3195139)) (node (lf 1053928081825431576) (lf 972878684514615316) (lf 1053928081825431576) (lf 1053928081825431576)))) (node (node (node (lf 81000834017446539126980612) (lf 1035913683047612444) (lf 792723697592205344) (lf 81000834017446539126980612)) (node (lf 1126003273486450858) (lf 125356808634426) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876069) (lf 139646433149004) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 936825693675814920) (lf 3424567) (lf 3424567))) (node (node (lf 10404224881745549475850) (lf 1116978477548535836) (lf 882806693175001126) (lf 10404224881745549475850)) (node (lf 56630687899719) (lf 139653278580836) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 137998105485324) (lf 1941677) (lf 1941677)) (node (lf 3506533) (lf 114361557975048) (lf 3506533) (lf 3506533))) (node (node (lf 125355869642884) (lf 1008911876090232872) (lf 1071965570347876414) (lf 125355869642884)) (node (lf 53331750412361) (lf 1053944574500208698) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 1130500273425743892) (lf 17114800375) (lf 17114800375)) (node (lf 12885426187) (lf 7453250294686092181516) (lf 12885426187) (lf 12885426187))) (node (node (lf 6936768500368374268044) (lf 8265006130714777223212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15034163412) (lf 8486484164185122619456) (lf 15034163412) (lf 15034163412)) (node (lf 3244301) (lf 1103496268921569316) (lf 3244301) (lf 3244301)) (node (lf 1035922479140667416) (lf 747687700647411734) (lf 1035922479140667416) (lf 1035922479140667416))))) (node (node (node (node (lf 548899) (lf 1144016568389681176) (lf 107764488110102) (lf 548899)) (node (lf 11215841098488869093392) (lf 1116987273641558060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241869853) (lf 981901273039798344) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 1130517867088445482) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 126454307012636) (lf 130854232637472) (lf 1204243)) (node (lf 35738356162593) (lf 15033172040) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 981901273039814740) (lf 15504007367) (lf 15504007367)) (node (lf 3195205) (lf 114354578178056) (lf 3195205) (lf 3195205))) (node (node (lf 990895282651824268) (lf 8412724189696705167388) (lf 972878685991010346) (lf 990895282651824268)) (node (lf 48933703852041) (lf 864791189785149494) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906513073) (lf 16443179016) (lf 15906513073) (lf 15906513073)) (node (lf 3408249) (lf 6051198665889813790732) (lf 3408249) (lf 3408249))) (node (node (lf 1333091880732508196) (lf 1026937269984591912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1744981) (lf 1144016568389910586) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 138001997414422) (lf 1007675) (lf 1007675)) (node (lf 1026922976333217803) (lf 738671705165348884) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 4630618117) (lf 116553870311448) (lf 91262015504410) (lf 4630618117)) (node (lf 65425170161687) (lf 8634103141776224976940) (lf 65425170161687) (lf 65425170161687)) (node (lf 2089185) (lf 1053962166686400584) (lf 2089185) (lf 2089185)) (node (lf 3195173) (lf 111058526748734) (lf 3195173) (lf 3195173))) (node (node (lf 85771907383428) (lf 7822257242551085383708) (lf 7969759141945038684196) (lf 85771907383428)) (node (lf 15235326147) (lf 119860995244116) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084363) (lf 9371999948313946046548) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375445) (lf 130849265942536) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 1026915279751708712) (lf 8781541988576371720240) (lf 2885984291)) (node (lf 15705137346) (lf 8043735279319965663286) (lf 15705137346) (lf 15705137346)) (node (lf 2056439) (lf 137998104739852) (lf 2056439) (lf 2056439)) (node (lf 3383707) (lf 909804095509020684) (lf 3383707) (lf 3383707))) (node (node (lf 128654404575394) (lf 11543347244) (lf 128654404575394) (lf 128654404575394)) (node (lf 48934106488855) (lf 9372062984415078187066) (lf 48934106488855) (lf 48934106488855)) (node (lf 1941693) (lf 138004682096666) (lf 1941693) (lf 1941693)) (node (lf 1053967664244621323) (lf 972858889278324756) (lf 1053967664244621323) (lf 1053967664244621323)))) (node (node (node (lf 79790579942186610048679940) (lf 1053965465221333016) (lf 909823886718533658) (lf 79790579942186610048679940)) (node (lf 136352328261814) (lf 125356540198966) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181475939) (lf 981901273039798348) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 1103496271471706186) (lf 3260715) (lf 3260715))) (node (node (lf 48929945346057) (lf 1026906483658915868) (lf 7969903257133114802212) (lf 48929945346057)) (node (lf 125908377182403) (lf 126458467762266) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224435015574619766954) (lf 9150639022727563657306) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3178845) (lf 101166478606344) (lf 3178845) (lf 3178845))) (node (node (lf 55528088969251) (lf 15704342568) (lf 1071965575314260038) (lf 55528088969251)) (node (lf 100344827939109294114947084) (lf 9371999931821271629878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007253) (lf 1103492968776024076) (lf 2007253) (lf 2007253)) (node (lf 1008892084880637963) (lf 891789696731185164) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 11068532859376786243596) (lf 837764093523214380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332287332425) (lf 1144019866924712000) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 118755108257824) (lf 3449251) (lf 3449251)) (node (lf 105557411561496) (lf 7453376399873705295892) (lf 105557411561496) (lf 105557411561496)))) (node (node (node (lf 11543879812) (lf 94568469331996) (lf 972867685371379744) (lf 11543879812)) (node (lf 12685107357) (lf 139650460008506) (lf 12685107357) (lf 12685107357)) (node (lf 107598678076771388835266596) (lf 1053962166686400588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 81366008102920) (lf 3440955) (lf 3440955))) (node (node (lf 1286173) (lf 8265096193911231774748) (lf 972878685722574886) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 136355146301546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833871) (lf 138000118751274) (lf 61030076833871) (lf 61030076833871)) (node (lf 3424615) (lf 108856349278216) (lf 3424615) (lf 3424615))) (node (node (lf 56628540153895) (lf 116553870278696) (lf 7674737355146901635140) (lf 56628540153895)) (node (lf 12396576851988690042896) (lf 102260353368122) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783927) (lf 1130511268542185492) (lf 17114783927) (lf 17114783927)) (node (lf 704523) (lf 7969786150348663422988) (lf 704523) (lf 704523))) (node (node (lf 8707709974640019669132) (lf 9371810775139363586092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136354476007636) (lf 8634085138372831739968) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162383) (lf 1130500274633703462) (lf 3162383) (lf 3162383)) (node (lf 589848) (lf 882795691481792534) (lf 589848) (lf 589848))))) (node (node (node (node (lf 1597573) (lf 1035933474257109016) (lf 130854232637462) (lf 1597573)) (node (lf 12886352044) (lf 8634031084182186917932) (lf 12886352044) (lf 12886352044)) (node (lf 6241820749) (lf 1053958868151468104) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 1130514568956166192) (lf 3293467) (lf 3293467))) (node (node (lf 3422740499) (lf 6863008536317934354460) (lf 936857579513495584) (lf 3422740499)) (node (lf 106115557171377) (lf 16643981384) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 8265123246295321624660) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 108856348983304) (lf 3424585) (lf 3424585))) (node (node (lf 35736342732817) (lf 9371954881531346681884) (lf 7674755355251759988778) (lf 35736342732817)) (node (lf 12101460473106039078920) (lf 9371810780636921724982) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974947) (lf 134703462531080) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 828743704692031500) (lf 3506553) (lf 3506553))) (node (node (lf 1400875) (lf 139646433148968) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400518164) (lf 9150566947541339553850) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056379) (lf 138004682096662) (lf 2056379) (lf 2056379)) (node (lf 123151745384459) (lf 81368021418004) (lf 123151745384459) (lf 123151745384459)))) (node (node (node (lf 11074183301) (lf 128649974611992) (lf 111055640723482) (lf 11074183301)) (node (lf 101717107957927) (lf 9371981911925203976236) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555735073) (lf 1035951066443415624) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211559) (lf 118755510911038) (lf 3211559) (lf 3211559))) (node (node (lf 954848892909928580) (lf 7822284264148849655836) (lf 7969786163542802956324) (lf 954848892909928580)) (node (lf 14161633475) (lf 128657088397396) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801067) (lf 1053965465221333078) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490133) (lf 101166075904008) (lf 3490133) (lf 3490133))) (node (node (lf 6644129827) (lf 1144008871808172072) (lf 107764488110142) (lf 6644129827)) (node (lf 59928820162635) (lf 9371900852629469298742) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056419) (lf 1103472078054785036) (lf 2056419) (lf 2056419)) (node (lf 3506559) (lf 765688905285713932) (lf 3506559) (lf 3506559))) (node (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713690646) (lf 981890277923422272) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 69826975227967) (lf 138000118136864) (lf 69826975227967) (lf 69826975227967)) (node (lf 774704900767711256) (lf 7453232284685629177876) (lf 774704900767711256) (lf 774704900767711256)))) (node (node (node (lf 106507) (lf 10469310492) (lf 118753161887770) (lf 106507)) (node (lf 34638576050203) (lf 139650191573046) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 1053958868151468108) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 666609712007053320) (lf 3522861) (lf 3522861))) (node (node (lf 48930482233353) (lf 1144000075715379228) (lf 7231889380094826070054) (lf 48930482233353)) (node (lf 125357547602052) (lf 125359358771296) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315742765) (lf 9150621011627589025888) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 882802288551657480) (lf 3440993) (lf 3440993))) (node (node (lf 88255274378863047984037892) (lf 864791188308672552) (lf 972891881070067792) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 864793388808405050) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 1130534357749841932) (lf 8121147479) (lf 8121147479)) (node (lf 123151745089547) (lf 828752500785184780) (lf 123151745089547) (lf 123151745089547))) (node (node (lf 130304007577771) (lf 8264979109117012951084) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933972287513) (lf 9150539929242110165056) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 1130496975964553252) (lf 3178761) (lf 3178761)) (node (lf 128649974317080) (lf 111055640674326) (lf 128649974317080) (lf 128649974317080)))) (node (node (node (lf 647215) (lf 8043555121041219354652) (lf 972868784883023904) (lf 647215)) (node (lf 864795044787617948) (lf 12885606464) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906676933) (lf 1035951066443415628) (lf 15906676933) (lf 15906676933)) (node (lf 3211583) (lf 909808493555515400) (lf 3211583) (lf 3211583))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 972868784883220518) (lf 15944730714125)) (node (lf 15436669122) (lf 837769591081353270) (lf 15436669122) (lf 15436669122)) (node (lf 13503516619794991923246) (lf 134704670924888) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441003) (lf 891820483057057800) (lf 3441003) (lf 3441003))) (node (node (lf 88859811120682653817520134) (lf 128649974579240) (lf 7969930297422576746566) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 1053944574500241466) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 972858891627593748) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 15301640203) (lf 936849886958714892) (lf 15301640203) (lf 15301640203))) (node (node (lf 4228259887) (lf 1008900880974020652) (lf 4228259887) (lf 4228259887)) (node (lf 12765696388745191374922) (lf 9150639008433912496192) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293455) (lf 1103489671985922086) (lf 3293455) (lf 3293455)) (node (lf 14630469656) (lf 101166210138134) (lf 14630469656) (lf 14630469656))))) (node (node (node (node (lf 106663500726404) (lf 5100863512) (lf 972886377069330454) (lf 106663500726404)) (node (lf 12282388643) (lf 1053936877918928940) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 123151745466440) (lf 15101305051) (lf 15101305051)) (node (lf 3490077) (lf 134703463465030) (lf 3490077) (lf 3490077))) (node (node (lf 115460667506835) (lf 7822239228152575868956) (lf 972891874627551264) (lf 115460667506835)) (node (lf 12953518256) (lf 14630469708) (lf 12953518256) (lf 12953518256)) (node (lf 131407143297191) (lf 8486511196778003169364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 91262015504392) (lf 3293515) (lf 3293515))) (node (node (lf 53330676293649) (lf 9372062967922403770396) (lf 909828291610361904) (lf 53330676293649)) (node (lf 50032947060803) (lf 1144014369366540342) (lf 50032947060803) (lf 50032947060803)) (node (lf 811091) (lf 138002668584968) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 7453151215494289850380) (lf 3375485) (lf 3375485))) (node (node (lf 90068884478223274941366282) (lf 1117015860944044072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237829) (lf 8634085135074296856634) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711434936395595868) (lf 138000118136858) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 981901273039798283) (lf 972858889278275604) (lf 981901273039798283) (lf 981901273039798283)))) (node (node (node (lf 73735) (lf 1026937269984591896) (lf 891802890870751258) (lf 73735)) (node (lf 135252279746738) (lf 102266795671606) (lf 135252279746738) (lf 135252279746738)) (node (lf 1585320401323032608) (lf 1053967664244621384) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326247) (lf 1103492972534120516) (lf 3326247) (lf 3326247))) (node (node (lf 10256777027746147745798) (lf 8633941003393546321948) (lf 909828290805055524) (lf 10256777027746147745798)) (node (lf 46734143692867) (lf 15033172054) (lf 46734143692867) (lf 46734143692867)) (node (lf 109412288176133265261609002) (lf 1144040757645852758) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490135) (lf 972867685371379720) (lf 3490135) (lf 3490135))) (node (node (lf 15235063971) (lf 589864) (lf 118759604551742) (lf 15235063971)) (node (lf 42336231399437) (lf 1116992771199778870) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 1130500272888872972) (lf 1859763) (lf 1859763)) (node (lf 102258473893899) (lf 909804095509053452) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 24741897609229) (lf 136350985551916) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882133) (lf 1144019866924679232) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884832075838) (lf 16844832800) (lf 1720444884832075838) (lf 1720444884832075838)) (node (lf 85767007469592) (lf 101165002375188) (lf 85767007469592) (lf 85767007469592)))) (node (node (node (lf 1155085) (lf 85767007567900) (lf 972886377069330458) (lf 1155085)) (node (lf 11585104751532957843482) (lf 116560715481146) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15504007331) (lf 123151745466444) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 765688905285599240) (lf 3260721) (lf 3260721))) (node (node (lf 10330573015638421438472) (lf 1008892084881031196) (lf 7305703377987562766374) (lf 10330573015638421438472)) (node (lf 1630279) (lf 139653010145376) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 9371999957110039068772) (lf 1941739) (lf 1941739)) (node (lf 3375461) (lf 12348538888) (lf 3375461) (lf 3375461))) (node (node (lf 94569074278532) (lf 864793387331960872) (lf 972885277557686334) (lf 94569074278532)) (node (lf 7449731143) (lf 9371810782835944980538) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 137998641659924) (lf 8523800631) (lf 8523800631)) (node (lf 1026915279751708683) (lf 828753600296828940) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 97318390243469) (lf 864785691287486508) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769369) (lf 1053947873035206720) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293449) (lf 1103489671851704356) (lf 3293449) (lf 3293449)) (node (lf 94562832187416) (lf 4161011734) (lf 94562832187416) (lf 94562832187416)))) (node (node (node (lf 3288473613) (lf 105563585773596) (lf 101166881308704) (lf 3288473613)) (node (lf 69823350956087) (lf 126456722931776) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 1053967664244621388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 2147663880) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875817996) (lf 1116978477548617756) (lf 8781541983078813581350) (lf 10478164982626875817996)) (node (lf 48933166964805) (lf 8043618185729653817398) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718439) (lf 16844505096) (lf 17114718439) (lf 17114718439)) (node (lf 3309935) (lf 972886377069330440) (lf 3309935) (lf 3309935))) (node (node (lf 15436406946) (lf 5771984936) (lf 15436406946) (lf 15436406946)) (node (lf 6107619411) (lf 8265096210403906191418) (lf 6107619411) (lf 6107619411)) (node (lf 16712130777) (lf 137999715434518) (lf 16712130777) (lf 16712130777)) (node (lf 16643981323) (lf 972854491232059404) (lf 16643981323) (lf 16643981323))) (node (node (lf 4228243495) (lf 1144008871808401452) (lf 4228243495) (lf 4228243495)) (node (lf 14832853195) (lf 119852807848008) (lf 14832853195) (lf 14832853195)) (node (lf 3162391) (lf 1103500667102363686) (lf 3162391) (lf 3162391)) (node (lf 15704342552) (lf 101166478606358) (lf 15704342552) (lf 15704342552)))))) (node (node (node (node (node (lf 548869) (lf 100061329932312) (lf 972874282441244694) (lf 548869)) (node (lf 35737416605737) (lf 1026915279751970860) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321755) (lf 136347495530568) (lf 6510321755) (lf 6510321755)) (node (lf 3424537) (lf 1130512369530224682) (lf 3424537) (lf 3424537))) (node (node (lf 3288604689) (lf 119857237147676) (lf 108863999754272) (lf 3288604689)) (node (lf 11732696719620923899950) (lf 14227767368) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 13208400242012121219110) (lf 1117021358502264908) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506497) (lf 4160929800) (lf 3506497) (lf 3506497))) (node (node (lf 120956816359564) (lf 8634058096983858167836) (lf 8781623047872106397734) (lf 120956816359564)) (node (lf 48933703852101) (lf 864791188845625398) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040730801) (lf 137999849668616) (lf 16040730801) (lf 16040730801)) (node (lf 3424627) (lf 666609712141336588) (lf 3424627) (lf 3424627))) (node (node (lf 22542605918217) (lf 136347495530536) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 9371900854828492554298) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 12349038614) (lf 1040507) (lf 1040507)) (node (lf 102259682131979) (lf 909808493555531796) (lf 102259682131979) (lf 102259682131979)))) (node (node (node (lf 4630585349) (lf 125351037042712) (lf 972891874627551254) (lf 4630585349)) (node (lf 1499191) (lf 9150566939844758159404) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 139646433149000) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 134706147819630) (lf 3277089) (lf 3277089))) (node (node (lf 10182981046451145187332) (lf 7084387479601361141788) (lf 7453232293481722200100) (lf 10182981046451145187332)) (node (lf 13356277955) (lf 16643981388) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 9150621005030519259220) (lf 2040037) (lf 2040037)) (node (lf 3244369) (lf 111055640723464) (lf 3244369) (lf 3244369))) (node (node (lf 87046201075363972785569808) (lf 94563100622888) (lf 7969876242132420296752) (lf 87046201075363972785569808)) (node (lf 99740291233317385788735498) (lf 1116992771199696950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 1130484879725854732) (lf 2007267) (lf 2007267)) (node (lf 3506557) (lf 765688905285681164) (lf 3506557) (lf 3506557))) (node (node (lf 129205167038635) (lf 102266124582956) (lf 129205167038635) (lf 129205167038635)) (node (lf 9002984002601856041108) (lf 9371981919621785370682) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 138001997414426) (lf 2007261) (lf 2007261)) (node (lf 1026943867054456843) (lf 891794094777696276) (lf 1026943867054456843) (lf 1026943867054456843)))) (node (node (node (lf 40133852274697) (lf 139646433148952) (lf 909820588183601178) (lf 40133852274697)) (node (lf 136352328261814) (lf 12214517814) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709823844560) (lf 1117021358502264904) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162411) (lf 1103496271203270726) (lf 3162411) (lf 3162411))) (node (node (lf 48929945346069) (lf 85767678918684) (lf 972867685371592740) (lf 48929945346069)) (node (lf 55531042086981) (lf 17046683734) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023324234498250) (lf 8486529214475047567450) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3473755) (lf 909818389160312840) (lf 3473755) (lf 3473755))) (node (node (lf 15235113123) (lf 15033172008) (lf 909835988728627270) (lf 15235113123)) (node (lf 100344827939109294114947140) (lf 9150593966940080570422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958549) (lf 1130511268005314572) (lf 958549) (lf 958549)) (node (lf 85766739034123) (lf 747674506507845644) (lf 85766739034123) (lf 85766739034123))) (node (node (lf 11068532859376786292772) (lf 819749695282135084) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526426882121) (lf 1035933474257207360) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 134703730999328) (lf 3227907) (lf 3227907)) (node (lf 1144000075715018776) (lf 909808493555859476) (lf 1144000075715018776) (lf 1144000075715018776)))) (node (node (node (lf 95118293049477) (lf 1053928081825529884) (lf 101166075904032) (lf 95118293049477)) (node (lf 137451504287914) (lf 126456320278586) (lf 137451504287914) (lf 137451504287914)) (node (lf 13134604257418382426180) (lf 1008926169741606988) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522871) (lf 972854491231649800) (lf 3522871) (lf 3522871))) (node (node (lf 10404368996933625331722) (lf 1144000075715411996) (lf 891813892429758502) (lf 10404368996933625331722)) (node (lf 56630151012419) (lf 128658296356966) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906676909) (lf 16845283360) (lf 15906676909) (lf 15906676909)) (node (lf 3539301) (lf 118759604551688) (lf 3539301) (lf 3539301))) (node (node (lf 1368103) (lf 1116998268757737512) (lf 936859778536783934) (lf 1368103)) (node (lf 53331750395977) (lf 1116994970222919738) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 134702523645972) (lf 16712130791) (lf 16712130791)) (node (lf 589835) (lf 7674611223571009454092) (lf 589835) (lf 589835))) (node (node (lf 8707709976289488486564) (lf 8412580083304722071596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136354476007636) (lf 9150566950839874437184) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260685) (lf 1103500666968145956) (lf 3260685) (lf 3260685)) (node (lf 12214255640) (lf 765702099425329174) (lf 12214255640) (lf 12214255640))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557948629016) (lf 111063023042582) (lf 77978150488493595035746308)) (node (lf 11215908654132681342992) (lf 1144008871808434220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321749) (lf 1008922871206674504) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 1130534359763107882) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 128653330300956) (lf 111055640969248) (lf 1543675923)) (node (lf 175926223028272) (lf 15301640264) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007335) (lf 1008922871206690900) (lf 15504007335) (lf 15504007335)) (node (lf 3162439) (lf 118753161560072) (lf 3162439) (lf 3162439))) (node (node (lf 990895282651824268) (lf 8486511165991677591580) (lf 909820588183765034) (lf 990895282651824268)) (node (lf 12101460473106039095364) (lf 8043645207327418089526) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1712305) (lf 16845832200) (lf 1712305) (lf 1712305)) (node (lf 3424633) (lf 6124985642184786214924) (lf 3424633) (lf 3424633))) (node (node (lf 1333088032240467976) (lf 1117009263874179112) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933972254741) (lf 8412697184591615311930) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089211) (lf 138002265882646) (lf 2089211) (lf 2089211)) (node (lf 1053944574500093959) (lf 747678904554307604) (lf 1053944574500093959) (lf 1053944574500093959)))) (node (node (node (lf 10000375941) (lf 5771984920) (lf 12348293146) (lf 10000375941)) (node (lf 11437512784544503578662) (lf 9150611975841031946284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2089179) (lf 1117012562409111624) (lf 2089179) (lf 2089179)) (node (lf 3227941) (lf 111058929401918) (lf 3227941) (lf 3227941))) (node (node (lf 954848892909928580) (lf 9371783744745506291740) (lf 828759099465662500) (lf 954848892909928580)) (node (lf 13624729795) (lf 123159530176596) (lf 13624729795) (lf 13624729795)) (node (lf 61030211084331) (lf 9372062998708729348180) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391829) (lf 747687700647411720) (lf 3391829) (lf 3391829))) (node (node (lf 3422855203) (lf 1035922479140667432) (lf 7969903263730184568880) (lf 3422855203)) (node (lf 15705260235) (lf 8265096208204882935862) (lf 15705260235) (lf 15705260235)) (node (lf 2023651) (lf 76973665943564) (lf 2023651) (lf 2023651)) (node (lf 3408255) (lf 972854491231731724) (lf 3408255) (lf 3408255))) (node (node (lf 128655344107691) (lf 116559775957036) (lf 128655344107691) (lf 128655344107691)) (node (lf 47834326425623) (lf 105558217130048) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 134701180551200) (lf 1810621) (lf 1810621)) (node (lf 1144039658134208523) (lf 7231862348601457147924) (lf 1144039658134208523) (lf 1144039658134208523)))) (node (node (node (lf 79791760533807327459983364) (lf 1144042956669141016) (lf 972874282441244698) (lf 79791760533807327459983364)) (node (lf 16644571321) (lf 126456051843126) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 1008922871206674508) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 1130534361910591562) (lf 3309867) (lf 3309867))) (node (node (lf 18143619751945) (lf 1035913683047874588) (lf 7969930278730879074340) (lf 18143619751945)) (node (lf 125908377182341) (lf 128657491050586) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 9371999951612480929882) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 909820588183601160) (lf 3318163) (lf 3318163))) (node (node (lf 55528357404707) (lf 16643981352) (lf 936859785516154954) (lf 55528357404707)) (node (lf 100344827939107644646129676) (lf 864793387868880954) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023543) (lf 1130514566540247052) (lf 2023543) (lf 2023543)) (node (lf 1026906483658555403) (lf 909804095509102604) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 97318390292645) (lf 837764093791649836) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769429) (lf 954868679890862144) (lf 66526963769429) (lf 66526963769429)) (node (lf 3514795) (lf 138003205521440) (lf 3514795) (lf 3514795)) (node (lf 4832165912) (lf 7969885233938512265236) (lf 4832165912) (lf 4832165912)))) (node (node (node (lf 11544002701) (lf 774704902646890524) (lf 792724797103849504) (lf 11544002701)) (node (lf 12953559213) (lf 12885491776) (lf 12953559213) (lf 12953559213)) (node (lf 13134604257418382180388) (lf 1117012562409111628) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473723) (lf 747678904554258440) (lf 3473723) (lf 3473723))) (node (node (lf 18143888236565) (lf 8412670146501176623132) (lf 1071957877524906022) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 139653681234026) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 138000521404464) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457383) (lf 111055640969224) (lf 3457383) (lf 3457383))) (node (node (lf 56628540137507) (lf 5771952168) (lf 7969885260326791331908) (lf 56628540137507)) (node (lf 12396644407632502292496) (lf 981886979388571706) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781943) (lf 1130512368053829652) (lf 16577781943) (lf 16577781943)) (node (lf 14630469643) (lf 882806691430170636) (lf 14630469643) (lf 14630469643))) (node (node (lf 8707709976289488437388) (lf 94563100852268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 134702523793446) (lf 3211535) (lf 3211535)) (node (lf 622616) (lf 909817289648668694) (lf 622616) (lf 622616))))) (node (node (node (node (lf 1335443) (lf 1053947873035026456) (lf 111055640969238) (lf 1335443)) (node (lf 1466419) (lf 9150539918246993887276) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 1117009263874179144) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 1103500667773452336) (lf 3375389) (lf 3375389))) (node (node (lf 5570224147) (lf 7084369465202851627036) (lf 972886377069330464) (lf 5570224147)) (node (lf 106115490054320) (lf 17046683720) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577781959) (lf 9150566961834990714964) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 111055640674312) (lf 3457353) (lf 3457353))) (node (node (lf 53330676293661) (lf 9371981903129110954012) (lf 101166881423408) (lf 53330676293661)) (node (lf 1663051) (lf 100060658991158) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 138001997414408) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 666609714825691148) (lf 3539321) (lf 3539321))) (node (node (lf 25841543503907) (lf 1026940568519524392) (lf 25841543503907) (lf 25841543503907)) (node (lf 119311307530437) (lf 9371927876426256826426) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007725) (lf 16844587034) (lf 1007725) (lf 1007725)) (node (lf 125351037075467) (lf 891794094777647124) (lf 125351037075467) (lf 125351037075467)))) (node (node (node (lf 13221666949) (lf 136347495530520) (lf 114354578259994) (lf 13221666949)) (node (lf 135802102669479) (lf 9150638997438796218412) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287299617) (lf 1053965465221333064) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 138003205521470) (lf 3227943) (lf 3227943))) (node (node (lf 116558702747780) (lf 864776896133988380) (lf 101166076117028) (lf 116558702747780)) (node (lf 15235375299) (lf 136353669906516) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 1117015860944044118) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539285) (lf 882795691481792520) (lf 3539285) (lf 3539285))) (node (node (lf 11208532131) (lf 12214255656) (lf 108863999754302) (lf 11208532131)) (node (lf 44535388921869) (lf 1008906378532274230) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 1130493675819008012) (lf 2056403) (lf 2056403)) (node (lf 3539327) (lf 101164465209356) (lf 3539327) (lf 3539327))) (node (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777753) (lf 1008911876090298432) (lf 1777753) (lf 1777753)) (node (lf 1720444884832141422) (lf 138000520839200) (lf 1720444884832141422) (lf 1720444884832141422)) (node (lf 10469212184) (lf 7305676346494193844244) (lf 10469212184) (lf 10469212184)))) (node (node (node (lf 221195) (lf 819740897712603164) (lf 909834881834975258) (lf 221195)) (node (lf 32439015923739) (lf 105565599039546) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 1117009263874179148) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 76967558873096) (lf 3178801) (lf 3178801))) (node (node (lf 10330573015638421454868) (lf 954848888547278876) (lf 7453250308979743342630) (lf 10330573015638421454868)) (node (lf 1026937276495052932) (lf 126458870415456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693645) (lf 9371981940512506298464) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 891809487940616200) (lf 3490145) (lf 3490145))) (node (node (lf 10773348923200854310916) (lf 100060658843688) (lf 1071975470918910040) (lf 10773348923200854310916)) (node (lf 7449747535) (lf 8043645209526441345082) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 137998641578004) (lf 8121147447) (lf 8121147447)) (node (lf 11543085067) (lf 7674584201973245181964) (lf 11543085067) (lf 11543085067))) (node (node (lf 103915460059301) (lf 8486340038001930223660) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526426865689) (lf 9371900858127027437632) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211529) (lf 1130500274499485732) (lf 3211529) (lf 3211529)) (node (lf 136347495235608) (lf 118753161592854) (lf 136347495235608) (lf 136347495235608)))) (node (node (node (lf 9961593105863934033926) (lf 8633850931400998748188) (lf 101166478606368) (lf 9961593105863934033926)) (node (lf 35738356244535) (lf 119859653066816) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676901) (lf 1053965465221333068) (lf 15906676901) (lf 15906676901)) (node (lf 3244351) (lf 936830091722391560) (lf 3244351) (lf 3244351))) (node (node (lf 18143888187405) (lf 9371900838335818137628) (lf 7305793449980110340134) (lf 18143888187405)) (node (lf 1884359) (lf 837769591349788726) (lf 1884359) (lf 1884359)) (node (lf 110621361574202983892762670) (lf 138004682154094) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3457387) (lf 936856480001851400) (lf 3457387) (lf 3457387))) (node (node (lf 88859811120685952352403462) (lf 136347495497768) (lf 8781587036667273412678) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1116994970222952506) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 1130534358286712852) (lf 206716307161204) (lf 206716307161204)) (node (lf 15435874315) (lf 972878683977744396) (lf 15435874315) (lf 15435874315))) (node (node (lf 3154468903) (lf 1026915279751938092) (lf 3154468903) (lf 3154468903)) (node (lf 12765696388745191374874) (lf 9371999937318829768768) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326223) (lf 1130512369261789222) (lf 3326223) (lf 3326223)) (node (lf 15033171992) (lf 909818389160312854) (lf 15033171992) (lf 15033171992))))) (node (node (node (node (lf 1089541) (lf 116553870278680) (lf 1071965570347876374) (lf 1089541)) (node (lf 12282388627) (lf 1116987273641639980) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 125351037157448) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 134704134553680) (lf 3522845) (lf 3522845))) (node (node (lf 1220629) (lf 8043600157037493141532) (lf 1071975465952673824) (lf 1220629)) (node (lf 106115490054320) (lf 15033172044) (lf 106115490054320) (lf 106115490054320)) (node (lf 9076870067985174806694) (lf 8634085149367948017748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391821) (lf 96760244731912) (lf 3391821) (lf 3391821))) (node (node (lf 10625612834976674545680) (lf 11543085096) (lf 972878686393663536) (lf 10625612834976674545680)) (node (lf 58829979623499) (lf 954863182198439990) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 134704670638088) (lf 811059) (lf 811059)) (node (lf 3391869) (lf 7674512144379207122956) (lf 3391869) (lf 3391869))) (node (node (lf 90068884532267570048622602) (lf 1117019159478976552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510599237781) (lf 9150593969139103825978) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056429) (lf 138000520839194) (lf 2056429) (lf 2056429)) (node (lf 1026937269984591883) (lf 738671705165398036) (lf 1026937269984591883) (lf 1026937269984591883)))) (node (node (node (lf 188423) (lf 1035944469373550616) (lf 909817289648668698) (lf 188423)) (node (lf 135252279746726) (lf 105565330604086) (lf 135252279746726) (lf 135252279746726)) (node (lf 12986944727638820388896) (lf 1117018059967332424) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408169) (lf 1103496271069052996) (lf 3408169) (lf 3408169))) (node (node (lf 10256777044238889312262) (lf 9150449837458353291292) (lf 936849888569327652) (lf 10256777044238889312262)) (node (lf 46734412161093) (lf 15301640278) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288167125515646877738) (lf 1117021358502264918) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539287) (lf 1071946878649925640) (lf 3539287) (lf 3539287))) (node (node (lf 11476983971) (lf 622632) (lf 891820490707484740) (lf 11476983971)) (node (lf 51132458688525) (lf 1144014369366655030) (lf 51132458688525) (lf 51132458688525)) (node (lf 1728691) (lf 134702523580428) (lf 1728691) (lf 1728691)) (node (lf 10469212171) (lf 936825693675929612) (lf 10469212171) (lf 10469212171))) (node (node (lf 59926403964941) (lf 139649520484396) (lf 59926403964941) (lf 59926403964941)) (node (lf 48934106603545) (lf 954868679756578880) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783983) (lf 134703328296992) (lf 17114783983) (lf 17114783983)) (node (lf 85767678558232) (lf 882806691967041556) (lf 85767678558232) (lf 85767678558232)))) (node (node (node (lf 42334217805837) (lf 954848888546983964) (lf 1071965570347876378) (lf 42334217805837)) (node (lf 11585104749883086422042) (lf 12482953274) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15772442819) (lf 125351037157452) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 792710503452475400) (lf 3309873) (lf 3309873))) (node (node (lf 32437539397651) (lf 1026906483658948636) (lf 7453277330577507614758) (lf 32437539397651)) (node (lf 47833655337027) (lf 126459138850916) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906726117) (lf 9371999958209550696550) (lf 15906726117) (lf 15906726117)) (node (lf 3391845) (lf 107764488110088) (lf 3391845) (lf 3391845))) (node (node (lf 125355869642914) (lf 1053944574500093992) (lf 909835981346619454) (lf 125355869642914)) (node (lf 1712209) (lf 102259682246714) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 1130493676355878932) (lf 7986798679) (lf 7986798679)) (node (lf 12214255623) (lf 7453232280287582666764) (lf 12214255623) (lf 12214255623))) (node (node (lf 130304007577741) (lf 864785691555921964) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426767385) (lf 1116998268757917760) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326217) (lf 1103490771363348516) (lf 3326217) (lf 3326217)) (node (lf 94563100622872) (lf 111055640723478) (lf 94563100622872) (lf 94563100622872)))) (node (node (node (lf 5435957261) (lf 10469572636) (lf 909823886718533664) (lf 5435957261)) (node (lf 34638576148527) (lf 128655746220096) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 1117018059967332428) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 90162369576968) (lf 3375425) (lf 3375425))) (node (node (lf 10478164980977407000588) (lf 1144000075715493916) (lf 7674755353052736733222) (lf 10478164980977407000588)) (node (lf 40136939708425) (lf 8412553067204515938358) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485287) (lf 16844537864) (lf 140203773485287) (lf 140203773485287)) (node (lf 3342703) (lf 936859778536783880) (lf 3342703) (lf 3342703))) (node (node (lf 126456052375714) (lf 123151745384488) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107586627) (lf 8412670162993851039802) (lf 6107586627) (lf 6107586627)) (node (lf 16712130745) (lf 137999849668630) (lf 16712130745) (lf 16712130745)) (node (lf 17046683659) (lf 7969885229540465754124) (lf 17046683659) (lf 17046683659))) (node (node (lf 7449468967) (lf 954857684640301100) (lf 7449468967) (lf 7449468967)) (node (lf 121510733439179) (lf 123151745384520) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211543) (lf 1130534359494672422) (lf 3211543) (lf 3211543)) (node (lf 16643981336) (lf 909820588183601174) (lf 16643981336) (lf 16643981336)))))) (node (node (node (node (node (lf 286739) (lf 1144014369366392856) (lf 1071953475719790614) (lf 286739)) (node (lf 35737416572945) (lf 1035922479140929580) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241869909) (lf 139646433067080) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 1130514568553513002) (lf 3490073) (lf 3490073))) (node (node (lf 5436088337) (lf 123155772080156) (lf 114361557975072) (lf 5436088337)) (node (lf 11732696719070832541742) (lf 704584) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 13208400238163494748198) (lf 1144042956669141068) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522881) (lf 107756703105032) (lf 3522881) (lf 3522881))) (node (node (lf 120958896808084) (lf 9150566931048665137180) (lf 7453277332776530870314) (lf 120958896808084)) (node (lf 44535120437257) (lf 864791189114060854) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941713) (lf 138000118136840) (lf 1941713) (lf 1941713)) (node (lf 3252619) (lf 666609712409772044) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663433) (lf 139646433067048) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569875) (lf 1053944574500323386) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 16845832214) (lf 1007723) (lf 1007723)) (node (lf 102260353220619) (lf 936830091722407956) (lf 102260353220619) (lf 102260353220619)))) (node (node (node (lf 1409392645) (lf 136347495497752) (lf 1071975465952673814) (lf 1409392645)) (node (lf 34638307680279) (lf 8486511174787770613804) (lf 34638307680279) (lf 34638307680279)) (node (lf 17114603739) (lf 1008926169741606984) (lf 17114603739) (lf 17114603739)) (node (lf 3293473) (lf 138001863180350) (lf 3293473) (lf 3293473))) (node (node (lf 117108525670547) (lf 837755297430192156) (lf 7969741127546529169444) (lf 117108525670547)) (node (lf 13624713411) (lf 17046683724) (lf 13624713411) (lf 13624713411)) (node (lf 16644882660) (lf 9371981933915436531796) (lf 16644882660) (lf 16644882660)) (node (lf 3260753) (lf 114354578259976) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 954857684640038952) (lf 7453376415266868084784) (lf 1335331)) (node (lf 129207314768067) (lf 1144014369366573110) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007251) (lf 137998104707084) (lf 2007251) (lf 2007251)) (node (lf 3539325) (lf 792710503452557324) (lf 3539325) (lf 3539325))) (node (node (lf 129205167022243) (lf 105564659515436) (lf 129205167022243) (lf 129205167022243)) (node (lf 9003002017000365523092) (lf 9150639005135377612858) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 138002265882650) (lf 2007229) (lf 2007229)) (node (lf 1053965465221333003) (lf 909808493555613716) (lf 1053965465221333003) (lf 1053965465221333003)))) (node (node (node (lf 40134926016521) (lf 1026943867054456856) (lf 972870983906312218) (lf 40134926016521)) (node (lf 136352328261814) (lf 119858981978166) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 1144042956669141064) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 1103500669249847366) (lf 3195179) (lf 3195179))) (node (node (lf 18143619768329) (lf 981870486714122268) (lf 7674737337554715590692) (lf 18143619768329)) (node (lf 97926090784102505085681668) (lf 123159932829786) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234498218) (lf 8634103167064992415834) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3490139) (lf 972868784883023880) (lf 3490139) (lf 3490139))) (node (node (lf 8338730055520019054755) (lf 15301640232) (lf 936857586492899398) (lf 8338730055520019054755)) (node (lf 100344237589254090412032012) (lf 9371972910223507357750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2040053) (lf 891789699885613068) (lf 2040053) (lf 2040053)) (node (lf 85767007469579) (lf 101164465258508) (lf 85767007469579) (lf 85767007469579))) (node (node (lf 11068532859376786292748) (lf 9371765739143089799212) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48934106505241) (lf 1053947873035124800) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293443) (lf 138002265882656) (lf 3293443) (lf 3293443)) (node (lf 327704) (lf 972858889278570516) (lf 327704) (lf 327704)))) (node (node (node (lf 94568470126724) (lf 1116978477548240924) (lf 882795691481792544) (lf 94568470126724)) (node (lf 12953559227) (lf 128655343566906) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382426148) (lf 1026940568519524428) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359035) (lf 81365337014280) (lf 3359035) (lf 3359035))) (node (node (lf 10404369013426366930954) (lf 954848888681562140) (lf 909828290939273254) (lf 10404369013426366930954)) (node (lf 56630687883331) (lf 136354877866086) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 137999716098084) (lf 1957999) (lf 1957999)) (node (lf 3359079) (lf 130854232637448) (lf 3359079) (lf 3359079))) (node (node (lf 56627600613411) (lf 1144019866924613672) (lf 972891874627551294) (lf 56627600613411)) (node (lf 44535388905489) (lf 1144016568389795898) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130743) (lf 137998641905684) (lf 16712130743) (lf 16712130743)) (node (lf 622603) (lf 7969759128750899150860) (lf 622603) (lf 622603))) (node (node (lf 8707655931444491223180) (lf 8486367059599694495788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16644776148) (lf 9371927879724791709760) (lf 16644776148) (lf 16644776148)) (node (lf 3293453) (lf 1130534359360454692) (lf 3293453) (lf 3293453)) (node (lf 12482723864) (lf 792723697592205334) (lf 12482723864) (lf 12482723864))))) (node (node (node (node (lf 1204357) (lf 105558217064472) (lf 114361557975062) (lf 1204357)) (node (lf 11215908654132681310224) (lf 954857684774584364) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321741) (lf 1026937269984591944) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 138000520953904) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 136349911810076) (lf 118753161887776) (lf 1812111379)) (node (lf 175926223028256) (lf 15435874376) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577847527) (lf 1053958868151484500) (lf 16577847527) (lf 16577847527)) (node (lf 3227975) (lf 2147696648) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732825) (lf 8634085118581622439964) (lf 972870983906476074) (lf 35736342732825)) (node (lf 12101460469257547055112) (lf 8486367065097252634678) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 130857723101360) (lf 16844832776) (lf 130857723101360) (lf 130857723101360)) (node (lf 3449251) (lf 6272559594774731063308) (lf 3449251) (lf 3449251))) (node (node (lf 1333091880732508168) (lf 1144030862041055272) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 102762974726248130400632900) (lf 8486484160886587736122) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056427) (lf 138002668584982) (lf 2056427) (lf 2056427)) (node (lf 119852807815179) (lf 792714901499101204) (lf 119852807815179) (lf 119852807815179)))) (node (node (node (lf 11074117765) (lf 123151745384472) (lf 4161011738) (lf 11074117765)) (node (lf 11437512784544503578646) (lf 9371972904725949218860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 17047486682) (lf 1144034160575987784) (lf 17047486682) (lf 17047486682)) (node (lf 3309861) (lf 138002265882686) (lf 3309861) (lf 3309861))) (node (node (lf 116558702747794) (lf 864776895194464284) (lf 7231916400593078714404) (lf 116558702747794)) (node (lf 14161600707) (lf 125358553464916) (lf 14161600707) (lf 14161600707)) (node (lf 59930564976683) (lf 1026940568519524438) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424597) (lf 765702099425329160) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 1053936877918584872) (lf 7969930285327948841008) (lf 2886000675)) (node (lf 128657491845314) (lf 8486457137089800208438) (lf 128657491845314) (lf 128657491845314)) (node (lf 2023635) (lf 134699569905676) (lf 2023635) (lf 2023635)) (node (lf 3441023) (lf 738667307118837772) (lf 3441023) (lf 3441023))) (node (node (lf 1053944578930204834) (lf 11543429164) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12618104419557713788998) (lf 954868679756546112) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1126034063100707004) (lf 137999715434528) (lf 1126034063100707004) (lf 1126034063100707004)) (node (lf 1144042956669141003) (lf 7969732111551181389844) (lf 1144042956669141003) (lf 1144042956669141003)))) (node (node (node (lf 79791760605864921497911300) (lf 1144050653250650136) (lf 118759604551706) (lf 79791760605864921497911300)) (node (lf 1531963) (lf 128655075131446) (lf 1531963) (lf 1531963)) (node (lf 6913024067) (lf 1026937269984591948) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 1103512764549021776) (lf 3391789) (lf 3391789))) (node (node (lf 48930482233365) (lf 1053928081825792028) (lf 8781623046772594769956) (lf 48930482233365)) (node (lf 125358554259650) (lf 136354072559706) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742821) (lf 9372063002007264231514) (lf 7315742821) (lf 7315742821)) (node (lf 3375457) (lf 972870983906312200) (lf 3375457) (lf 3375457))) (node (node (lf 55528357437477) (lf 17046683688) (lf 972888582535184458) (lf 55528357437477)) (node (lf 100344827939109294114897932) (lf 864793388137316410) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523817079) (lf 1103496267310956556) (lf 8523817079) (lf 8523817079)) (node (lf 1053928081825431563) (lf 936825693675978764) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 103915728511147) (lf 837764094462738476) (lf 103915728511147) (lf 103915728511147)) (node (lf 53332287332377) (lf 8265096213702441074752) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 138004682096672) (lf 3547567) (lf 3547567)) (node (lf 5771690008) (lf 7969903248337021779988) (lf 5771690008) (lf 5771690008)))) (node (node (node (lf 94568470126724) (lf 774704902915325980) (lf 101166210138144) (lf 94568470126724)) (node (lf 12953559197) (lf 12885524544) (lf 12953559197) (lf 12953559197)) (node (lf 15369789637) (lf 1144034160575987788) (lf 15369789637) (lf 15369789637)) (node (lf 3506491) (lf 101165002031112) (lf 3506491) (lf 3506491))) (node (node (lf 18143888236557) (lf 8486457122796149047324) (lf 882796790993633318) (lf 18143888236557)) (node (lf 1630402) (lf 139654620758136) (lf 1630402) (lf 1630402)) (node (lf 69826438291535) (lf 138002266234954) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359083) (lf 114354578505736) (lf 3359083) (lf 3359083))) (node (node (lf 88858040197222780681601030) (lf 123151745351720) (lf 7969930296323065118788) (lf 88858040197222780681601030)) (node (lf 12396644407632502259728) (lf 1026922976333365306) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1144050661371723958) (lf 1130514567077117972) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 15033171975) (lf 891813890684928012) (lf 15033171975) (lf 15033171975))) (node (node (lf 3288719403) (lf 954857684640268332) (lf 3288719403) (lf 3288719403)) (node (lf 51133398212635) (lf 8634103152771341254720) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244303) (lf 138001058676774) (lf 3244303) (lf 3244303)) (node (lf 14227767320) (lf 972867685371379734) (lf 14227767320) (lf 14227767320))))) (node (node (node (node (lf 1597587) (lf 1116998268757737496) (lf 118753161887766) (lf 1597587)) (node (lf 3959873587) (lf 9371900847131911159852) (lf 3959873587) (lf 3959873587)) (node (lf 6241755165) (lf 1144030862041055304) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1130534360165761072) (lf 3391773) (lf 3391773))) (node (node (lf 12013707411) (lf 819740898920677404) (lf 1071965570347876384) (lf 12013707411)) (node (lf 12953551032) (lf 14227767372) (lf 12953551032) (lf 12953551032)) (node (lf 16577781927) (lf 9371927890719907987540) (lf 16577781927) (lf 16577781927)) (node (lf 3490121) (lf 118753161592840) (lf 3490121) (lf 3490121))) (node (node (lf 35736342700049) (lf 9150638988642703196188) (lf 882806693846089776) (lf 35736342700049)) (node (lf 50033081294923) (lf 1008906378532159542) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007715) (lf 138002265882632) (lf 1007715) (lf 1007715)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 58827831877675) (lf 1117012562409111592) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307530389) (lf 8412724206189379584058) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007709) (lf 137999715434522) (lf 1007709) (lf 1007709)) (node (lf 128649974611979) (lf 909808493555564564) (lf 128649974611979) (lf 128649974611979)))) (node (node (node (lf 13221798021) (lf 116554004594712) (lf 118753161642010) (lf 13221798021)) (node (lf 101167352135846) (lf 9371999926323713490988) (lf 101167352135846) (lf 101167352135846)) (node (lf 1585320401323098192) (lf 1117015860944044104) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260711) (lf 138004682096702) (lf 3260711) (lf 3260711))) (node (node (lf 47832447000599) (lf 8265006121918684200988) (lf 882806693040783396) (lf 47832447000599)) (node (lf 8338874188302428700867) (lf 139652204838996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 1144037459110920278) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359063) (lf 891802890870751240) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 12482723880) (lf 111063023042622) (lf 11476967587)) (node (lf 51132458688581) (lf 1026920777310191670) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056371) (lf 1130494775330652172) (lf 2056371) (lf 2056371)) (node (lf 2684551179) (lf 76969974906892) (lf 2684551179) (lf 2684551179))) (node (node (lf 26941055131661) (lf 126455380754476) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332287348821) (lf 1035933474257174592) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 16443179040) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 819740897712504856) (lf 7969759133148945661972) (lf 819740897712504856) (lf 819740897712504856)))) (node (node (node (lf 352267) (lf 864776894657396764) (lf 972885277557686298) (lf 352267)) (node (lf 11585104751532957909034) (lf 12482838586) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15369789603) (lf 1144030862041055308) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 76967961526280) (lf 3211569) (lf 3211569))) (node (node (lf 10330573011789929414664) (lf 85767678951452) (lf 7969759143044550311974) (lf 10330573011789929414664)) (node (lf 1026937276495052932) (lf 128657893703776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 9371999954911015813216) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 909823886718533640) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565667) (lf 1035927976698888232) (lf 891820483057057854) (lf 125905692565667)) (node (lf 5302214727) (lf 8486367067296275890234) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 81372115058708) (lf 8523800679) (lf 8523800679)) (node (lf 981879282806915083) (lf 7969732107153134878732) (lf 981879282806915083) (lf 981879282806915083))) (node (node (lf 95119232770189) (lf 8633913990591875072044) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 981890277923536960) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 134702523777060) (lf 3227913) (lf 3227913)) (node (lf 139646432772120) (lf 90162369658902) (lf 139646432772120) (lf 139646432772120)))) (node (node (node (lf 1140957193) (lf 100066027552796) (lf 909820588183601184) (lf 1140957193)) (node (lf 35738356244527) (lf 123158187999296) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369543845) (lf 1117015860944044108) (lf 15369543845) (lf 15369543845)) (node (lf 3277119) (lf 972858889278226440) (lf 3277119) (lf 3277119))) (node (node (lf 51129505521685) (lf 981870486714236956) (lf 7969876236634862157862) (lf 51129505521685)) (node (lf 15436669122) (lf 7822257256844736544822) (lf 15436669122) (lf 15436669122)) (node (lf 16040943847) (lf 137998104625160) (lf 16040943847) (lf 16040943847)) (node (lf 3244399) (lf 972885277557686280) (lf 3244399) (lf 3244399))) (node (node (lf 127005875298467) (lf 139646433034280) (lf 8781623065464292442182) (lf 127005875298467)) (node (lf 6107603027) (lf 1144016568389828666) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 16844537878) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 15704342535) (lf 909804095509348364) (lf 15704342535) (lf 15704342535))) (node (node (lf 4228243499) (lf 1053936877918814252) (lf 4228243499) (lf 4228243499)) (node (lf 12765696388745191309338) (lf 116553870311496) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3195157) (lf 1130514568285077542) (lf 3195157) (lf 3195157)) (node (lf 15301640216) (lf 972868784883023894) (lf 15301640216) (lf 15301640216))))) (node (node (node (node (lf 872488965) (lf 5771952152) (lf 936859778536783894) (lf 872488965)) (node (lf 12550824099) (lf 1144008871808516140) (lf 12550824099) (lf 12550824099)) (node (lf 14832853149) (lf 126450683002952) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 114361558327376) (lf 3178785) (lf 3178785))) (node (node (lf 46731190542357) (lf 8264961085922410414108) (lf 6272640672762163413028) (lf 46731190542357)) (node (lf 1597507) (lf 15301640268) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 9150593983432754987092) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 12348293128) (lf 3457357) (lf 3457357))) (node (node (lf 10625756950164750401552) (lf 819749693805658152) (lf 909823886718648368) (lf 10625756950164750401552)) (node (lf 58829979639883) (lf 100061330112566) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 138003205521416) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 7969660049559096819724) (lf 3416479) (lf 3416479))) (node (node (lf 90068884532267569981440010) (lf 1117021358502264872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 9371954898024021098554) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056413) (lf 16443179034) (lf 2056413) (lf 2056413)) (node (lf 1053958868151468043) (lf 747678904554356756) (lf 1053958868151468043) (lf 1053958868151468043)))) (node (node (node (lf 319495) (lf 1117009263874179096) (lf 972867685371379738) (lf 319495)) (node (lf 135252212596902) (lf 12214403126) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305049) (lf 1053968763756265544) (lf 15101305049) (lf 15101305049)) (node (lf 3424553) (lf 1103500669115629636) (lf 3424553) (lf 3424553))) (node (node (lf 10256777044238822162438) (lf 9371810766343270563868) (lf 972878685588357156) (lf 10256777044238822162438)) (node (lf 55530505183301) (lf 15435874390) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176132714901618730) (lf 1144050653250650198) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359067) (lf 101166210138120) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 14227767336) (lf 909834889216999492) (lf 12013854883)) (node (lf 59928551710733) (lf 8412697182392592056374) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056518695862450) (lf 101164466003980) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 837755296490422283) (lf 972854491231764492) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 26941055082509) (lf 6863008545114027376684) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348809) (lf 105558888251456) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204511772910) (lf 138001863180320) (lf 140204511772910) (lf 140204511772910)) (node (lf 981870486713761816) (lf 891813891221798932) (lf 981870486713761816) (lf 981870486713761816)))) (node (node (node (lf 80999653353768227677749252) (lf 85767678656540) (lf 936859778536783898) (lf 80999653353768227677749252)) (node (lf 137451571470514) (lf 119859250413626) (lf 137451571470514) (lf 137451571470514)) (node (lf 15772442787) (lf 128649974693964) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 101164465094664) (lf 3359031) (lf 3359031))) (node (node (lf 50029725442067) (lf 1035913683047907356) (lf 7969786164642314584102) (lf 50029725442067)) (node (lf 47834058006599) (lf 128658162139236) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726061) (lf 9372063008604333998182) (lf 15906726061) (lf 15906726061)) (node (lf 3424613) (lf 108863999754248) (lf 3424613) (lf 3424613))) (node (node (lf 125355399856260) (lf 1144016568389681192) (lf 936857579513495614) (lf 125355399856260)) (node (lf 44535523156041) (lf 954865381221662778) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 1130494775867523092) (lf 7986798647) (lf 7986798647)) (node (lf 12214255627) (lf 7674593209172499939340) (lf 12214255627) (lf 12214255627))) (node (node (lf 103915460010125) (lf 864785692227010604) (lf 103915460010125) (lf 103915460010125)) (node (lf 136904298930389) (lf 1144019866924793920) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178765) (lf 1130512369127571492) (lf 3178765) (lf 3178765)) (node (lf 94563771711512) (lf 118753161642006) (lf 94563771711512) (lf 94563771711512)))) (node (node (node (lf 2214731785) (lf 10469605404) (lf 972874282441244704) (lf 2214731785)) (node (lf 69823216705591) (lf 136352327729216) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808365639) (lf 1144039658134208588) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408193) (lf 91262015422472) (lf 3408193) (lf 3408193))) (node (node (lf 103914386137229) (lf 8265123215508996046876) (lf 7969903258232626429990) (lf 103914386137229)) (node (lf 48933703852103) (lf 8486340043499488362550) (lf 48933703852103) (lf 48933703852103)) (node (lf 139654017663206) (lf 16844587016) (lf 139654017663206) (lf 139654017663206)) (node (lf 3482023) (lf 972888576092618760) (lf 3482023) (lf 3482023))) (node (node (lf 15436529831) (lf 125351037075496) (lf 15436529831) (lf 15436529831)) (node (lf 14698586323) (lf 8486457139288823463994) (lf 14698586323) (lf 14698586323)) (node (lf 16711884985) (lf 138000118136854) (lf 16711884985) (lf 16711884985)) (node (lf 100060658843659) (lf 81366008119316) (lf 100060658843659) (lf 100060658843659))) (node (node (lf 7449600047) (lf 94563771973676) (lf 7449600047) (lf 7449600047)) (node (lf 14698569931) (lf 125351037075528) (lf 14698569931) (lf 14698569931)) (node (lf 3227927) (lf 1130500274902138922) (lf 3227927) (lf 3227927)) (node (lf 17046683672) (lf 972870983906312214) (lf 17046683672) (lf 17046683672)))))))
set_option maxRecDepth 524288 in
private def p33567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9e457d53019b8e471c6e152ff8df219da97ecdb325c636ba97dc07f010614346e452f980ea17ac38b8655041d4bde6c785051b254bd614481b304254bce70782291b014bc6048805704a608a407192d924a2183a919cb4b16b148c600680752462170a6eac58f0b2637549198dfea5c704dc971461380aa184a977c13703d119e69768de903f219e2976c58f0b2607440d64df59bea19e62818dfc8c270a0407186790d9a184a975c13702b54ba62f680748143008401d807f01da013494780a0a5cf37fc972c2531c1d4b8e2c78593039a06ba952d27d023937369528dcca5c3094c07152dd807601dc96e52df8ae209326aec01f0042357469292b31ac54b7602f804d25b749ec2f152d9812202e296bc25303314b56202837b07e94b4e950818b0c821c42950c541254147c610282908c7f47c431f52d184f20a32967c1b103d54b362c78593255d4b2e2818dcea593140c6c946698e3e19a2963c03b00fe047405c92510c454b1637c864aa587127c0af52bfa57e33f2960c68f05d54afe2c78d771b2a031c3fd52bd8d5219ec2f452bb854a0bba95cc64d0d9a179a95bcd97256b076c10952b383b649c2958c70d0d014abe09e81b0a55b1fec559809f1119171e326800d0d9a171a955c1db00d54aa62ba92a78b361c2c38f871c8c831bfc32052a5a54a35e40698cfaa54b032c0648cfe9b9b36446e680c71a3d17362e686b2a547475421c52a18a9e15d294fc49902fd4a7639686c18e3e1b02386c70f0e194a6e2f980748d771aec36b87328d5b1c7c3565295865e38ba8d8c1b11c012d2e144858f0b262d2c94a91b0a52f163c2c99296a53316342c7859313ae28dc13c89e8a4df04bc9379220a52f2d645a5c58d0b1e2d2c13a827f17e92d2e2c6858f169609e4588529584f62c022dcc5590b714a4e71783591c6d4a4610b827f04b11ca6395872924094a3e2fb87190ba94a366cd84b51b4d35660f781f11bd134ae9468d591a4a03b46954d5981ea03bc6ac528d9ab636540798d30a51700fc2f8863700ea13bc0ba528983364a1e03a92310c8d4a1638b8644a50716442c78e07238e3812940c7070c6949fe0c181871a0549f6311927b8e0e175a93ac03f030e49d293cc431085d37d62c8858f06b20d6c6fb91c71be9493e01e8075249e02fa333c72b0ccd49de042808119fd494e3239253041549d6010804a8bc31c642f0521da43a082a8d0c5910b1e36646d38481238e3692380c5210b36468438052738bd601d22e8c5d10b7149c60178066a4df066c936c63324d71c64323526981de01d403085eb0e2e177a933c35906b6390a932c5ef00e9498e383868ea4c318c492e525f824e06c292ec12f02e1496e2c8858f065949662c8858f06b20d6c70991c71c21495e048924ca4ab012c00080b8a4a71c6432b524da49a01d2928c7070bfd493e2ff87070bdd49362f8848b0171197603a85f3041a17262e4865ca49712d46c6524980aa015c6cd5247826a4916017815aa48713a44db52418e2e17ea91fc0eb01da019c0168d5ca47b00f4011807f018e012c6bac0751aea174a91dc6f90c2148e638b8630a46f1c64306523583da48ce09b81b08d1b1c5c34652318e3217b2917c61f023d48b630086f90c6d48ae05c804b245317ec38b85d2a44f188438c85f6a44b172431c52238e5a1bc638f86f082c718e403a85c90be505760ae801102c54886097816ea43f082490ec0750caa35d638b85ea9aa703ac07680ef1aea354c90dc02d00cd486672491c71c99485e09a8178a42b153c2db9193a32615ca909c013242300640ad520f8aae48362db85d18e52174438dc71b0b3546562a791948ccb13ec2df45cf8b9e1992905c13f028214fa2e6c5cd0e25482620881110871481e2a88572a40b153c8f951e5a3ca199a2e5c70d0b961a0414652038aba0b8c1d752018ace151c1208580a3ff46dc00d51fd8ab616e28fdc119051d47e633e865f8e56197a8fbc4db0b5d47d621b86ad0e3e1b428f9c5850b7147c62e58680a3df02dc11747058e0a1482357c70f0d5d47b62c685630b7d181e2e68606a3d701241e38e8ca3d30b8c0248ede8d7f1cac35f51e78d7e47963958708a3c7172c331822e8d6f1cac35b51e18b26097c130821f0355118600a801708c1477e2b083c323bb02dc1d851db84de16ba8ecc57323af10dc8eac70d0e1e1b4a8e9c54507720dd41c751d1801e473e00b82d0a39b00d416c4139827204dc8df51cb826e07540d451c9855a0ca28e3c2ad065d4716055801502bd470e10591c18c621c5c32a42638b2609a413151bf8b26098a8dec58d092b09b42d7448b8df21802178c2f10916125429f51bb8a8611b48dcc59b0dbe1c3c39051b7827204ec29f51b58ac610ba8d9c5470ac616028d8c58d0b1e164c5d451af888216ba8d6c2a7065146ae15282f0a353166c146871d0e3e19fa2bbc55507b615da8d3c4090b120c7426891a587e6468e2cd86bf23431cac38d519f827a06a28cec5410aea119c8cdc70b0dbb1c7c36e51998b36194437f8722a32f1624204831d07f146562ba85b723271c248c8c72b0e51463e2a08553079215da8c6c54107ae15e28c5c5410aaa15da8c4c3810706006a8c3c58b042e09d412b5185827a06028c1c405230316241bd83f2a2ff0efc1b2917aa2fb05ac0c545738a8215ca8bdc2e30619) (ReplayFast.packedGroup 6 0x4bc1298b03050219d433b87070df218d49458175262a373a8d0c0511b7537460fe803b01024be257dc1f10b1a163c27f847d02e24704107470380a22bec6dd45218e3e1c0c2904afb8512366402885370a5608a411f8afb169618046ca49518b1a164c4ac863784f22542300c055045207ec01d8dd11b9a4b6430086f90c6e192c9158187030a36d497e8213025e094c71ac1b30331374602a85910b1a37446e18e3525ca372271ac03b0b221634041830106a601d42f58717085e1a8c218836e9ba3015401d85910b1a163c8e38dc7085e0c7c18e84310886372404180750bd617bc38b87070d4617fc31a836925b201249154d9980a236c25f3c5910b1a164c57d827504f62e52586c5910b1a164c5868be704fe2d5269bc2a5073e0b422fdc0330155080e0d9921a82e700ec0c280230095014610180c700fe00ec0288d37261e05cc6d08e0f01224b6496385fb01d603bc38b8df51a82174c02692b3004637620b9c0511a6e4c3c10180c700fe00ec2d0858f0b2607ec5a081851b3206b46e8809125b24b1c2ff80eb01de1c1c0b9867505320a041298d392566374a6e8c58f0b2606b4924803b257e36746cd812f0a1a140c6d48dab06aa12d403a91a10bde4a040ba4d999a6e031c028807f03f62d040c2930f040616842cf8d991b3a365c0ed8109042205ca6ccc0c70b42024496380eb02e6357e10882989a6f014410180c700fe00ec6cc8df101224b6471a92c70bfe34dc07580ed0e0e357c33a921b1ba237a4718c1f70cb7094c14040518406031c03f859300a236646f88e351a6e196c07580ed1abe486c6e88de904a649e47188808a4f336646f88de904a616842c9829914a937460d9803b25da075c6f58dd103e606240118209009646c693d86588cb738d469b8d990406031c03f858f0b26047433c862504fa094c37c8de90cb606c40d692ed026e06cc6f58dd10312082271acd9900aa080c063807f0b1e164c077811d0cf2189412986f91bd217940d681b3003e017a718d2ed1bd2094c33c80ed1abe084490d4679812201546ac80e280a3031c03f803b0b42167c1148da11c620154048867901d6041c0848051023a00b414c86230c4a4bb438386f91c0217142eb85ff0be207d405d80751c6a013400682df053e0bbc7144e3580464aac6ec4679845238d2101c289040619e411480511c6b37d406385910b1a46c421784311c6946c600e801f00d2350271acda100fe00ec02685d70e0e188c93c811e9c63163c2c98127025e46c26fac5910b1a4adc7188df51c4e0c2471a92e5888610ba6facda10122031c03f803b1bea02ec2fd87170c3e49e408f843106e149e607680ef1ace180c6a04df58b22163421784431c6a0eac95d8e2880a316341148da10122031c03f803b0b2203ac6fa811f0c461c1c2eb85ff00a202ec21792b71c62110c71a83ab061249e295bc301060e49e671492bb1c4d37d62c6859124f101462d0859f021203ac1148da1018e01fc01d804d00a2008c0c392f125e535662c8858d0c1a1c64310930c8cf3164c2c68203018e37c413a827b1015180e016806884070a24063807f00764b940b98d9900aa4b642fd86010e2e1be42ef85d30be2180c03a82031ba2008c02581891bd6084c33c81b3262634da101c07f0076080c025801d003e34dc95980671bd6075c6ac42039b320154144807f040637ac95982131a6e06cc6eac01f2625180e6f8828b1bea37aa0b9c5910b1e4c3c6ea8d9d257e05cc6cb92e30a0636ac196928c82e7031c03f803b0b1a163c0c281291682180c0fe86cd1b5618e40b94dd5a61e4adc063807f0076015496c85fb0c021c5c37c85d30be218dc9858d3b1baa007c0c2804aa61f031c03f818703e22d02985c03b018e4b6430086f90c6e17ec38b85d30bbe4adc03f858d0b1e4c2c9888b41009607f40018023261e05ce0b9931588fa13fa988c07f0076061410981b3262a4c440fe8503261d4c5602a858f0b26049c00181b11a724c4e077805ea62317c402a80750c6e16442c6858f0b2605d423e84ff261e13ac9458ccd1752038448c530f9c1a4b8c6f3530b8076031c96c86010df2192c31b85f100aa01fc2c6858f025e07d403a817508fa084c27f81b30336066427582531c6d4ade063807f00764adc02a92d90bf6180438b86f90ba617c431b864b261e061c0c28dd525da084c95a81b31ba604bc0fa8503033601d40ba84eb1bcd37562c6858f1baa04bc0fa807502ea496423e84ff1c2d4b9614485a10b3e042498592b700aa16842cf81090076031c95b92d90bf61c5c2e986010df218dc9878185030e17fc383860f012203ac07192f125ca3752978d2ed256a374c9788dd8a61f031c03f803b0b1a163c5a0804b03e207d40fe8003004637540b992ed08fa13fc70652b7818e01fc95b8b4103e207d46ce92ed1b354ade0c38185256d4c3693c811ea56f4adc6ce530b81d6031c03f803b0b22163c6cc805501224b6430085ff0df21c1c2f8860f01c60394985832d1bed4c2e02a85370a5608fc6f88b4b04ee0c7c03a530983ee07bc707449b893613fa983c1ff1c194c16145820ea60711f40bd525f8b1a163c24984fea4ab163c2c9922102de497c6bf522b8b1e164c910816f24be36ca5a0c03b0c061b3431c816f000e000c91546038076176c301925495f716442c685931682)) (q (ReplayFast.packedGroup 6 0x94c6c080e91b2a00240038d45033206cc033868f060235421d6c0eb00a24b346d980ef0c0634e2101c0eb00a24b3492486a50076180458180750bda1c64323849b040203846c08d95075a000c0118d5d1ba634d41018198875b35dc02892cd24921a9401d8601160601d42f587170ba6374421883ad19e237246bc8d5b0602030c0264cf18816037c02892cd24921a9401d8601160601d42f787070bfe03b46df8d5506f633c21d6cdd10862014496692490c022c0c352803b00ea17b438c864701c2126c2f787071b02365420580df01d617fc6a28d7b1b420eb467880691a6133c66bb8051259a4924352803b0c022c0c03a85ef0e0e17fc2f587170c3e174c2c180c725b20134091822506022d2c7288e0b19e212b4259822a9ba316442c6842e9b7f03b46cb8d549b43014496692491af6365c6988db31b4236ba6bdcd7f1a4e35ec6d0d21b1b3304ac71a4d978076031c05d4d9581de36cc6d7812b037606626a2c051259a180458186a50936492401a802d1a72358c6a24d8181d6014409a92b302f634ac01992c29aef143424d468f80a24b3492486a50076180458180750be21be433b85ef0e0e1a3c24d82eb08fa05fc109822505120a026b1c03b00ea17c437c86770bde1c1c34785ed0e32191c17e82a105d611f40bd817f024e08940cc92f5050134ee02892cd257e4a346d54325896a0c925d1c2510e0119e602892cd1b3600ec6bf80c725b219e45adc27502392c0e0fb930692bb17bc383868f053e006401d82fd26060baa352c60105b619d692d86748c73031c33c45f3a4f61a9224dc5f31c1e01442f985910b1e18e492c8e17064238441ab832d1c250c862c6858f0935002e0fb82530012002c0748321033d18e602892cd249217cc6ff81f7007601d42f787070bfe17cc6ce8051259a37fc129803b0b4216746da8d81018e024405c8679044a03ac07680ef1ac634ec90b81e5243517ce028925f0c7236ec4ae8051259a17cc31c9249007616842c6858f0b26373c58880750bde36546d982990e0e094c5ad8b590d1e12d45d1495d8c72373c01d80510c724b342f98dbb249225746d984b5162201d42f787070d1e2e8c5818d9497472c4401d85910b1e13a46e391c7065e370c14f82a705d60bf46df4b0384a618e402892cd249200ec03a85f10df219dc1438225259a16842c6859d0b26485c6d781e5036a2762115c22b044e1c024aed249257e36cc129895d0c8e1c642f68b1100e925762c78593033a08144ae470380a24b347009249007616442c78023025600340cd829f096a4a5231cc051259a492401d85a10b3a180414c85f30c7206cc0f2813524b605ec0bc8499044a19d403a865d0bde0a2c3838da11b1217fc06392d88ceb499c72483571c9918e602892cd249200ec31c80c71b1235fc33a8b03036a1c0a581c1b70ce918e602892cd249200ec2d0859f160618e402d801f02122e8c0db86751b4236246fa80ef25b919d62c68593051619d494c865d13d613b46d54ba38b42167c02d810900a24b342c68d9b1c0235fc077828b012219e4963827f117d2c0e01d80230312012c2eb87070cb2082c98281b51c0118e602892cd0c7235ec6ec8d971a6a48fc6e982530cf118e631c80508e0701440638d27248e35ea33ac28b04a6272231cc13502f6127c0ae4601a4be01422f9d30903e63802107c20f03fa07fc6f8420f9bfa07ec71b416382c605c2028c0510a6e14ac2c6858f0b2608fc6c48d771afa083c0c381851b0235ec9718d7f04a6140c6c985f302d62c0c2748b008be701446be820f030e36042818d771b1206146bd92e31afe094c300805503f635e403f803b0b1a164c33a85f30c722e9233acd930b2214cc295858f0b26067c5d18647093a1c648e385ed1b1a0d6403a463980a235f410781871b02140c6c98d771b1206146bd92e31afe01540fd8d7900fe00ec2c8858f096a13b46c680750a1a471c19785ef1b1e362c14f870706024b022f9c5910a6614ac2c78d93093a12d48e38d8c841f01446be8d891af214dc295823f041e2d2c5f386011aee01540fd807f007619d431c86cd0be601d418f925b1b1919d60fd858d0b2605bc13a827b12bd083e0288d7d0c0235dc02a8d8903f635e403f85370a5608fc01d85910b1a163c107817108fa19d427f8d811b2612046c591c71b1a0d6403a85eb0bda1c5c38c85df0c8e1c0c6bf8253096a067a33ac6011aee01546bc807f1b1200ec2d0820105324a5c57d8d9309d63742300c58f0b26049c09781b11afd083e01d80511b1235dc6be8d7900fe18040fd86310e2e195433a820f25e519d60288d7900fe35dc02a8d7d1b1207ec01d86390d9a17cc03a86350e0e19d432485e70e0635fc09782530506067c27692c88e0735dc02a8d7900fe163c2c981ad25da06cc6ea8d268c0301540fd85910b1e164c92a86390c6218d436687170e0e17cc32a867500ea0a041298d7f036206b400c81b3065e08246c68d8106b20d4497b4051807614dc29580511b321c0c8d081fb045208fc8e08d95251601dc300922b1a6218d497687071b6619d432d528b845207ec8e08d9500aa00ec300922b0c721b342f9807525962c462c8858f06b20d6c9804601845236542d0858f05322c343008b10a4f306cc0d651c19b2a06140c3822903f600ec2c6858f0b2601546da92fb25fa) (ReplayFast.packedGroup 6 0x17c437c86770e0612d425884ab19d637a4114813115e22c4c2ac8ba28e0737f470682290cb518e62c785930c724b9c9194251896212ac578825116251a962d0859d0b1e164c91a81ac8b67083c2c785b30b2606c409b81270d4a00146828cff24ee49fc01f828b15f51a960028d088d33001468b45b3841e168429b852b053208fc2d98253000a164c6828d0919fe33ec145822915e11a3e129828b16b22d5418e8b4e8b3f17c403a420f841e0c860028cfc841f001468780051a2e140c10785a10b3e14dc295823f06424b8c976810900aa00142c8858f1a0a33ec6908cff1a0633dc01f822906b200a40778079114249a418e889c864314dc295823f0a060c822d9c0051a0d066612981988643001468382530641094612885b30e011a36449827b11490c86002858f0b26341467d83211a4119e60028cff010e346a33ac28b023917be2f78d928c73384c6ff84b51c2d1806491892104f224ca2fac49302f517be25a8d7e8bd71a342e945c797ce2c3225bc1f5244112b601d80750bd61c5c2e9804f0006058a24dc03705a50eb62c8858f065d0c962748b70864308a40ccc4b51601002e30686470d32002a099c30706d104c602a81988017094c0fb80550b0616342c7859307e20fbc00584b50646067c0ce8ba909b2001c0958133026206cc2d980e301d601743808ce324e2339a18cc2291681080e0f981fb1bd506660488229249d039e0cf800701c5037600f806280e349ec32440098b26163c0d880190b220cba002c0050102020c0048d9d1b52496c2828d3a80a3126417a4009800a01fc92d8dc700a24b346d986011b9e12d42c8858f0b2636ec004825317220c6c5b94009800a01fc03b8d3124b6371c02892cd1b6618046e784b5010236d403892491b76094c6bc8091001236bc09a807383b64912004c03b004604ac2e3819e800b01442c8858f001200146d291c7064234ea002c073001201449669249007616442c6858f0b261a3c3008005095a471c06e80e70c1a1c642f680750e064a4c1298b95172218e42768dce81cf0394073809104a6362206ec05100121a3c9669249007612dc1d68074800b180403980090b2216342c785930406001433a91c72526094c5ca8b9109da037418c8b6c800b03ac101860100a20024347807309364b34924803b0b22163c03a85eb0bda1c5c38c85d30c1a191c34c81990bde471c2fa809101d2094c6dd8e2f1bea031c1928005009917d66c48d8d00160c922f7ce2904a619e2101c60100a2002434792cd096e080a0cccdcf1c6e354c12981b301d2001c0cc40df8bea01d2039c00900a216442c780730d1e17bc35284ad238e0c8494982530e0618e406f47039b260d646c644ad8012014496692491b86362c25680c71ab11a969668e05064212da347c68f03ee07e471483211c6d1a3e9668e011c0a0c8458145ef80e6002402892cd249200ec2c8858f00ea17b438c860d0c8e12b48e38321075a17bc07180070122067c9258d928bdf01cc1d685eb0e2e187c2c8858d04a61c0a1d6c5ef0e0e17fc2f587170c3e014496683ad1c0112b66c58e051c5202449704073895a180403980df9622373a039c051259a002425b807301be0384075849b249200ec07680ef0d1e0d6492d8d6f1a9a390c959921b1bc206cc011812b0332192438385c5001a0a7c177468f81c2163c2c980dd063e0c5c5b944b7a5060d6470644ad80a24b3430084ad09672c0c67844ad8c0203840758009093601449669249007616442c780750bd617b42f787170e321c1c2e9861f0c1a191c34c85ff040619e48e384ad1b9e36ec6e3800b096a0c8c0ce805d036601b469844ad81be102c07080eb0012126c02892cd249200ec2c885830b1a03b4077868f018e365c96c837b044a10bc2188123096e1a9425684b3096a38bc677822a8d4b031c02892cd249200ec0cf8b4b000637d402644b7844a160c67a8e3701ba2d2c25b84af04551a3e6aa8d27256635ea33cc0eb1b8603b40778d6d1a924acc90d8d991bbd080e02892cd249200ec03a85ef0e0e17fc0048e051b6635fc06392d9044a4a7a06ec5910b1e4862004c051259a492401d86010d4a00246d58d9b040607e403a40098012180402892cd0b22163c2c980dd0cf22e447008e370d1e12d4717467981ba002433c8dbb0c72362233cc0df0cf1037606e80090d4a180402892cd249200ec4ae807519e338040fc8e3692bb00242c8858d0bd61c5c30f87039b763624063930c8d1f014496692490d4a00ec00486011c6e38040fc80750b22163c197895d054e389a06ec0dd0cf303ac00486a50c02126c02892cd249200ec7008e371b7607e407680ef00ea359c6a085ed2566486c38c8dd90366170c323870280131a943008051259a492401d8b0300ea0024101c6a50c0201442c8858f1a760cbc4ae82a71b45002602892cd24921a9401d8601160601d42f787070bfe17ac38b861f04060eb41018d7700a24b3492486a50076180458180750bda1c64323860d04a6038c0048007012206640d9868f0602363a1d6c6791b65080e02892cd24921a9401d8601160601d42f687190c8e183424d80eb04060eb46958cf104a6358c0748007011e06646b581b31a6b00c40334cf19b6603b46b043ad840603ac6bb8051259a4924352803b0c022c0c03a85ed0e32191c306849b075a))) (q (q (ReplayFast.packedGroup 6 0x16148fe404f8076013a025c03b0095013601d804c897f161c25f44bd8b0e12f225dc587097512e62c384b887ef16241fb43f38b120fca234c54308d111ae2a1846a81c70154071416f807e05ba031c05300c5066e02b819a81cb015407242eb80820baa02fc05300bd0c8e02c832285db01041764175807e05d20b8c03f02e102fe01e80be817700f405d40bd807a02f2030c05300c10e4e2a28392872315141c8419f80ae067a2bac5410ae916d62c285b484af162c12b43f98b120fe21fac58907e909762c5825c84b7162c12d42598b1609622bcc5410af10e3e2a2838e8b6f16142db45bb8b0a16ea0cec057033911b62a1846c88cb150c23244678a86119a350c70f0e091a7e38786ea8d3b1c3c35c46938e1e1a4a331c70f0cc5181638786048d331c3c36f460d8e3e183234bc71f0d39193e38f864e8c2f1c7c30b400d8e0e0032316c7070c5917e638385f88d131c5c93946878d121a1a338c6890ce1194e34486528c871a24321461d8d121872304c6890c111a5636b86d48d1f1b5c363468b8dae1aca33dc6d70d4119e636b86968c371b5c30d46778dfe1bd2332c6ff0dd9197637f869e8cb71bfc34a46518dfe1b82326c72b0ddd191e39586e68c8b19ec37e46398cf61aa231ac6cd0df518be366862e8c4b1be431245c38e32170a318c7190d1518ae38c862a8b371c9c2cd46118e4a166a306c71d0b35182e391859a8b8b1c842cd44198d961062006c5c50019170e2e1800c8b8f01fc01d85c68bff00ec04080cd030e008407685c6896f00fc25b45f7812202e601e80b88be3162496a45b98b0a16e22f7c58d0cc9131e2c784c68b7f16342df425f8b26097a1d1c54b0745132e2c784ca88031644200447b8a9211ea1d4c54b07510e962a583a48743152c1d043a78a960e9a264c58f099113162c784c48b03151c2c042658b260992130c59304c117b615682ee8bcf001468f45d7800a34522e0c0051a09113e0028d0286fb001467d4255800a33e20dcc187010a04bc02a81f1007e023c06680ed004249d42e985d50bae1c5c38c87070b82182c31886450bee188c00685b301ca4974910819b0146047c227837d04aa157c0dc840d0e01171e952804a8b67015404780ed01c5168622e801a8a571bfc32844b3819a03b4258c0e70239041613681e4820704142d6810285cb07cc042828b04110a7e02b82530962038a073c0570c4a188437c87190c96183407340e9807e08a496c407580ea03a4878911f20a244347769015053e031c846429f853e3f14016812f00aa061c0f880810a5606cc035429f812202040978055030e07c401f802124ea174c38b85c10c6249cc0068171053e0b948ae803f09660bdc2e9847d0e2e4982259c04b004a4aec8ac431f8d460db2141c055096503a603a831f21ba435476290431fea07cc02b8253010202442d080e901c60fb483880c7051603b47d985b30c8e1c64310867302460a0c21885b1085d16ce016805703e6067c0ce8127025606cc0ad90a48b43094c02b81f30c221be4325819f033a049c09581b3248a429218fc1fb063e08a47e990031d123ff402a81870102094c097819f0c8e1c6432b93051fb912ae01680aa863f0c7c74a904b07df3f4c9879032863f07ec01f805507de094c097819f0c92191c38387190c6a19cc910865b063e0a2412143ef8956441a03ac5a100ea0fbc86e90d51d8a410c7ae81f300ae094c040801f036e067432686cd0bce017c276c0ef20e10fbe11483ef1fa501d62d084ed0b42015403a90dd21aa3b147fa8f5d03e6094c01d81b7033a192438385ff25b2031c838407580aa00fc0fd85b31dae441c8018f6904a604bc0488077003e067c32486470e0e1c642e286350bda00340ba8075053e0b9423e82f7224d16ce0fd803f00aa12ac129812f033e192432387070e3218d433992210cb6061c1458ea489573ff42558ecc8b4343c488f9051221a3bb47bb81f100aa04bc0c38081036e14ae929819a89db410c74a904b1e76411401f81fb030e014c0db926e896703a4258c3f1033d12ae987907687e34b1430843ef80aa07ec11490031d123ff479581870102094c09781b724a6067a18fd11b030e3b82128c7170c1508ae029807b037e00a402f420f800a3432005c00b064104c609a85f48017001468780051a2e04c400585a105324b3400285910b1e164c6838d090d1e33fa005c1990d32140c09892cd24924b3425980050b22163c2c98d211a0e0d6425a825317221e3400587190bda01d4286867884074a1c0cf4131864204c40ccc0051a1d04c62d9820f040601542d085370a5616342c78593053204c46fb8e131c9a371c01f828b010a08fc6c6929704522bc4589825309da381c93c865c8263168410782990b6614dc295858f0b2608fc09881ad0d4a075c1158db119ca36d46e78d791b5e08a40c18951033108ae0d985370a5608fc2e383ef07e2080c02a858304a20a2c0429297063e17bc25884ab0be233a46be822b033117c601f865c8bdf37f46f3803f0306487a128c5370a5608fc2e383f10b2637ac6768e1725e606645a591a715ea163413c8b268333171c1f783f10b0616342c98251252d04c629b852b047e168414c82030b1e164c31c81311b6236cc6e78d7904520662098c5c707de0fc402a85830b1a164c1458085252e0c7c2f7803d00ea) (ReplayFast.packedGroup 6 0x43203ac02505fa0bac2f5804c80c7017c391811e800b01f4015834300c5000600080051d9a41dc0638ffc803b00c40354005800201d400e820300fe01dc7a6835f005a1c1405e8dc5000a0784034401d8002080c00e9033018e3f4a00ec075000204ec101850d003902fe22f85a0803b04bc01f820106c2007405f80c70a060b2205fc12f03ea094c0cf864b25fe192492890991fba0d4c04880cb04520a0c05f8e31050e15641bd83af05221a1c35e4361a11a031c80a435f86be3f740668f8486bf030c0638fa68593407c1aa9022840704ec0008ea504063a52158c4250b5d080e7768e89025e07d4129819f0c964bfc0488229053e043c718413b80023b1483880c71fe903a615882af0a7d007602b81f704a6080a001c22901d248b40b740018002000c041807f003a01d205ec1dd00d501c635086c307e5000e00080751d4a021c2868efc80030004822910d000607ec05e8055007e01d409d818521521cac7b183610592007c2fe848b0bc217642cf8061009a0d7c038436181de41da164c0e91ff904ee88681fb06323ff205ec0011d9901c6286911280cf0d541a991510e1e451200ec50d21310006033800100ea000c00e9051206601c40c2903d1e76007c0fa812f00ae00fc05e804d0ba617542ec92850d1217843188625033606cc09d80eb01ea01747cb80330d52057400a846308ee02cc82a838b059104ee030811f06c21c9a05ec071030a40f479d81f5025e04ec05e80eb0dce06cc0ae847720aa1434219905e817b00cc0fa812f1fa608a405e819b03661aa40b9c015015502f60fa812f00ae00fc324926b24a24a0497480bd02ea0b7c23e82f520b104ee8198f3b1f2e040c07a85030a1213243e1407183ea0c647e9401da0a240cc2e381f5025e01c400e85d30bb248e49428625096e2d6c0cf401d82e6012c81e801d03b61b5c09d407183ea03ac959903d00e206cc03647278a1a417a392c2930b5d171e0c2872b207910ce00f8307068601341b1d2db00c106f631c836e8003019c00185c7030a07d4097807500020d8c8618f77003e423407786e7036606f40ae847722b210cc311927b009a0c1c39244339c5a38ac100811d023e46a4286843322c90d8e03a800300ce171c0c2800103ea04bc02b803f04a6067c324864b24d649ec928862525d203a47958fdd003e03bc08f804d08620d8c1b8901e8e43129412640018e4207d40978057007e094c0cf86490c9649ac93d92512476189497480e91fda4acc07587271fba000408f804d06c6143480f45c780ce000c2e380748e4b14348b245c783ea04bc2e3901504a61e340cf80eb0c9249ec0b9804b1fda007c39247218e56430a2e3c1f5168208a489b822504860a240fa812f0e424054129878d033e03ac324927b1fba05cc2e38fed0e4b4acc7954721851207d45a08229211a1bbc7e285c71eee142c0d981db00e2430a285c02d00d513b626d87208963490491740e789b613e4264406780ce3a52039c4050b89019e00181f5025e3bb4129819f0c9249440748e88800f142c2d740039d8a000c7ae8077003e4354821807521e207dc1298067000e177c02f81b320e212c4144821280cf410c00184ed1eb9000e03390d5208643c4001904321aa41c487881f700ce3b1403f825301ce047c00385d300ea0154039804d1f6600b439292ab21491c9601d812b033e49ac97483630e4901ce0478073053d019e03a8ec50076410c02a90d501d64acc852812b20e201fc0768fb3005a019c0d985030a1a440487e81f906aa4a223c6c0070ba6012c001c00100060a7a003c25303ee09449428727000e067a395c02f255501ce093812b00e64292393c25301c51c9628690fc896704ac0cd84b302a518ee322863a8e47178431045c7803e03bc2e3472188a6132a38fd27d023d1b8693d85f924a21b8402646e7803e01dc373471d873e473c0584719806a34da38bc2d30032057a387c49105ed1c1e28385ae83c303fc2d741df83c2077c2d74705820201a2381c4a502b91c060b086ff80320b4a37ec5470b5d079e344922e827704ec3e941e383ce16ac0f1413b82b604ec26546fba37211aa37cc01502c1184e0f786128deb00bc03446bf8d7e0fca377c0ed0042171a376c47702b90b5615282d480e304ac011819b00e2012a375c4df03d11b9e02f92b903351b8605183b901751b7e2cd8687051d0aa615582a90a7d17de02592290bed1b5e01781e100d519ce0f781b50256184e929819a896718b432443ef8c2208f634a8436833b19ec3084075833a01d4112823d223e412c8838ed703ee094c097819f0c92494483e90030503031c2fb423d833a01d411e8ecd20ee08949878ffc847b067403a8225047a3bb4846930f202908f609781f1044a08f40c38ea51d2a0a2c1298e31033e49ac339423d825e07c411284b70c6649ac0cf825307de3a5211bc2370a6208f20cec075044a410c87890d521ba094c0fb82811eba06dc0ce864b25fe38c414590708503410c87890d503ee094c86e8075044a3b14040907105160a0425986731f6649ac016819f033a001c0d9861301d601ba0b1c03f02c517462c285d0853f07dc14f46d580ae4b5a099c08302651b360f993048143023c05046cb80a64b72363c58523291ae601991c481bb014c06e46b38b164a42354c03302b51a962c292148d47)) (q (ReplayFast.packedGroup 6 0x86411c50a387be160284cc69908cd0b2616491828507133426d877909c21dcc14186f30d32112c3b3901f057e1d92846c14f0ea141f60a784d7172941de0a784d7031a2e5431ec6dd0c7941c600a800f02bd417e119817ca0b304d40be50378e26481a172c1b505c902ce01980b29e7f101c79f4d03858a340a79fc41508262362695cf3f1a5640da82ac421074541462ae85530ab2337a825ce0b1d06382c0648e9e9fc70b14160896899df007c677416f825207ec0b7484f909e01244d04f938a9e3f8a70bc13d035533be03b8cef009512c670b81871f250a0606384b10501410e429886b029e222216cc42305b140f60d281e4a06714b429285330a7240c6905817aa05f18ac3195023877a0f0c1e48c9ea03f135423250158aa211246e18574a00713548ce4171890205c27fec40706ee0e3a7e0c70b080e0ddc7e04fe3a32616d27eec27b1dd933ae675843c9fa7056c23d4fc58a96151c1f04fc18d5a0e3a7d9c3890a7d3cfe07a80ed1e7d3e9e297853d047d3e8e10785ae9f43110c1b84f9784f23bb27c9c18521613e1e29c83a69f0b08a4987471f818e1c7c0254f81825205ba7bbc197230d3da62e685789ebb39bc7df83011f813d367a68edf061244f27a6c30305f63b727a4c5530ae53cf608a843c9e6f0c048a94f2b8616451a77ece45060e38e2776c7292541195e3158656863f1a2418f4ee18432097a76bcd1f09053b36843830121093b160c290bc853f04bc14f4ea58896133c2334e958892119218cc1fb06313a3e74781850312440c28690de9d1f429c86681870a1a42ca72bd00b018e420a72ac2fd22813946728903101e63d2a728c0f501da3ce2589c549162539362a785b49c9309e49024e439c8639ac72980ef1cd1390e7218e5701e63a3a721c0f501da395271bce2f1dbd38061358e009b1b135c6c64e3586ea480a718c26d04220a72717c301060e44f2716c4e5237938ae27285ae9c53140c8f64e2786ea0e3a150c3ab1fc501d615080749c2f428c0c490da9c27060c0c28ed8841746c41054e119fde3aec063906a8c633fdc0639072858f18c41634e0f9dca03247414e0d81823a0a705ce0b018e03347c04e0b9f42030c7ec4e07851a381634387349c03107c0834dff818e03347c34dfd84ce0a626fbc41f0b5d37d60c38185215904ee2d3813a9be347e41474deb8a7214f40a34de98432379e134825e9bc304a40b8c1fd02e1377e21283a09bb3126468d469b811e03cc07246358ad616fa191c32309e618d434d4dd5856a14fa6e9c2cd006611ea6e8c1191b9f192c2bc4dc9856a0caa362c6770d89371e1338be69b8b1fdc444809f155d370e38586dd08c936fe2c982670b5d36ee26c83449b6313546d84db5858236ce22584649b630afc2324daf8972488c2da4dab85822bc26d4c5ab0b520424285c50b020d369622484d508ca0d146d1c67b0dc53686305865d069d367620283f29b33135c0a782050395365e13d828e9b2b3afc87182fd21c9364e35b83b09b1f105404f8d5c8bdf15a42f74d8d829e11b26acc4d11ab1362e111853e9b1333ac21c46498aa619226c0c70b0ae535fe345838e9afb104c1af4d7b89ce16da6bcc4e70b7d35de7d08f9101de3c4a6b7cf9d01de3c2a6b6c54104fe1b1a6b5c44b08cd359e18e84b89ac70c741f94d618ac247ba6aec375077a0e426adc40f0b89356622581971aab0c7425e4d5386fe1002244c4890a7d04ee09d81ea9aa3182c32884648bd717ac25d422f845e173c2ba4d378b161832698cd311a6d35162aa8d449a6334c47d180f31e9135368f1872e9a6f34dc8174d498b9e08ba6a2c22f0ae6173e2e787149a8317341c84d3b81ea03b479e46a18d421cba393c7270b892c0e581838e9a7313e42874d379f2603d479b4d3181da03bc78a4d2b81e63d42693c13d02f534864c58979057e25aa68fc5130a360eba0a2c58509a613a490741438286051429f4d1b826a05ea68bc1850252054268ac1d100d5343e2ab85b69a1b450c18391529a130734683c13703511ca639487089a0b466c2ba4d03889611aa67fc541254e462a67ed29d07e933ee121858099f3007c19a806099ef0c2c183901899eb00cc0584cf18122038a677d2db00bd33ae34a8610871b0c241c68ceb009933b604680911e0d33ae94780a299d3138c0354ce7806e11dc0af4ce58ada14fa671c4bb032646fa5f3c219237d2e8e0b590e0972b11242334b5b8c8e1b6a5acc4210b5d02d621083a0815f02d400780ae96ab0dfc1d04b4b855a0bda5a0c6990de52c9e2c885ae962713842d74b118a8e0b6613884e30b5d0b3e167801305b12c3601882a705a12c0e3458610960310741bf83a295f7133c1414af18d5a1b74232851b071d257620982c5069925461bf83a684b709e412d4923878210e2490c60b0cee12f2452c1a504c5228613585ae913b114c26248938a5216ba3e9d1d50ae51e3634587130ae51c9e35783908e47153c2b9470588ae115400d42eb88220baa36bc2690b5d080e20382028c974ac4147464987760d7a2f5c6770c15171e0d284c68b430844287448b89f216fa1fcc13703550a0e02c805705050d8638686f286bf4a9c2b942eb80aa014c08a80fa85931b0c143c70d0ae50a0e22584bc84070ddc1fc41e1801e056a0cfc03100d104ee2a4815e821b116426240bd8846) (q (ReplayFast.packedGroup 6 0x28a651484d109a6280a514cc7509b228a281bc68b206d49ce1e69272a6df32841eb8c16a6db14ec12f5367a6ce2f3a9b5c20505194da65498ad907962ad29b3c3d7175d4d9659683d1162d4d8e1ba8b02a3f310348fc534f843e46fa811d363079e4d3c41f902319214d8e9b2927326c54d966468c9f078a30329b1cc37077232d29b0c54f0aaa15445a44fd38032004c22a8fd2a3bf0dec8ef535f90822b6456183c30ff94d762c4858715994d6e2aa855314894d661f483a0a6af4d5c3f583c3150d4d5e1ec83bf0fe121069a78840a6ab1504886535389b22a8a9a8c40f080a2a6a9a7c3db07820f5c40f484190820f241ee8c1a9083208c1e28840843f087c110801aa69b15542a98b0aa69716242c38ccaa6930a9c1954a37946e13442698a0c946f28dc26c8c869b770d946dd534787820f5c6125257807a495a95bc3d9256d338e22684e919c528d651a84d109a6282a51aca3509b232129a2c4e10df9381e70385b6a6874a84384919125a94d061e08f92a67f46dc0ad533d84324cee135825e999b16142c48ccca59b162496653398822103c4705337854e0cba99ac69d0d854cce26a8610a663138c36b532f87820f5c610532d89ae4052995c40f080a319a7a5c10f1e954ca613d85b8a64f2a742048ac6a64b2b542028acaa6474c8c443840b158d4c8e202841111094c86298825ea63f0d9421b531d8aa2154c65d531b876a0d7e2a0835ea633466c2b95317829e24f298ac41d06fe0e845809313854e4c4601a82d29b4713846d1530d8a9e154464149e5899e2792985d30b11c6103c488530b882e104463b530984f6462c3849305a3221a8a5e0d305081e104446e48b7a6122f0420b88b6a613103c20888b0a60f105c430530598e2105c4854913a60a31e420b8912a60b103c20888e499a333442078c7ea6074c0c54e8417110d4c0e207841110fd4c0654f841711114a5620e837f006e00cc1d3527f89c249fa8d4c2052351488e27492952446343a97ecc970812315a97dc5470b2608642b3853ea38f471c0d545a189c616822e5c5cb0ae94be68eb8722a5ef08641324d05899e34146d952f586f63242979d29524464b52978c4d70c194a7e160929ea5db0b046da8d7f9afe1b8a974c37519614b9e8dc8db2a5cb05e424e51c788ae471a971c4d525c30b1458152dd87960b041c751a38a8a468a96dc6990d014b66203841315354b5e203841318dd4b5627485570b694b361bb8b02a5970b1457852c9829e467294fd29f0d620e3a963c407082610346324cc3880e103466149e589a62792962c09f0ffd0d861b084b8a58711242a8919ca583053c4a552bf879a2b528f1c44d09d2478a95bc11919d52c0e2a28b02a567151c6df52ab95de13a4573526fa4de2a02952c115021e1fd2921d2431379368e93f832a88d70d346d1846aa53f19446d9529d8aa215d294cc413082a21fa94bc35d09ce143a6eac2b31ba94a1e2679286a523133c948527f8032004c93f5295889a13a425c529389a613444d55291858a112c2c3928aa51f01741a6528d858a407a945c5c50d32407a944c417152d31ee1338ee0945728ac26b84d5141128ae51584d918f54a1e26984d114094a0e02e86110cf60d3293fc2b5054e3f4a93cc2d108f523ae93b927911aa103c47552798822105c62652778826103420a88da91672ef420b88b2a4eb08040f2527387762aea937c4e914f549ae80f919b0e4549a626884cf11b936961b28da4a4cf135480a5261855a0caa92fc949129e252c2748d0ea4bb133c306525b8a921b5a92cc5870896133c92ad1b908cd24864908772a4a7015402987751a4e1204798524fa3120e841d182a7014e006a36bc5930dad492e2ac85d0a493492461883dd108d49261eb83db1049491e08a87c2a48b1f4c21c42878a9e0a1a91fc26d0df948ee2a0854315c1464e13a9192a47309ec8c950dd8aa6437291ac017002602c2919c24d1bad48be2ad827b0b6d48b62898572985f0f44617522b8d161b8a914c1b100320cba8aed15d0e5d44de2c29136a4430eec560521f8e1615e28f5c57f1d3d479e05b91ea9b3b0ddc6ce854f23cd48661dc8abaa42b46442dc520f95e21c2a686cd0d1dc947f6009815ea3cf479c2ba51f9879a0e4a8f7d1d50af11ca63948572a3c70b8c24151cf889a13a425f51c7826e11ea8e2c5732383154c56251a18582474a8cac54f0ab22b0a8c9c64b231545960ac847aa2bb1c3495051598a82151455a51378c1a1c2c95051278a9e4672490c5431241447e1e583b7150d446e08c87b4973f04dc0af4b99973213a45cf49218b0e133c2258920a22716142a7835ea21b4a9c2bc51078a9e1554529510195c2133c57550fd8b16161c53350f18b0a161c57650dd87820d7a1e7c3cd079e1ff286dc11519d51c7e03f871e86470d641914dd187b63742031c07900c50a0603f82808277168c09d4da5857e3692001c1fb0005340e2678d02a07b137c81e4db5899e36d268bc0231a2d417e20283f6886701f421946ef819a1bba36ac1f70da91b3604286cc8143033405046cb803e1b2a363c5410d8d04fe09f905e9b4f09ec35140dd80ee03726cdc26704bd002602a80591b4e015c0048d9a8aef15042bb489d89ba2272819c48d20654356196832b06fe0a9c1d350c38b0a182a2e6c5cd231d42a63868574a14b) (ReplayFast.packedGroup 6 0x75c0dc940b04e22c9ca164ccf952a333c5538cad19b24de4670542d80b650b2a05c05b0806107ca05544f886e50325cdcb9b1f2550b6811942ca89b265c4ba9379130950b6649940b9f825034a05843725574aac5754fc195b62a9ca0b8fc12859512e26c89869a93153c6a48722a89325d44cd83651309509e24f9426a88f15b4a22c21d0a7d504662b84d119552bce13c8af2a56f09e4352495b896a0c8a4a9c40f256d18de4ad863712a537d6a088eb31bea42829dfc3d716bd2f4e5e982791705330e9df8cc2a887263c7fe8998a8832adc56d8a95158a10348e9543f94d2065c575543da2ba10dc5cd543b99c2065c5d545cb84f2172a259c023030a12caa1cc1a90995274e4e589d513a6273c8bf89cca7674ecc7c9421d843608729d9d3b31f2e275427489d6a7674ecc4f45427a84e0072a17d3c7240550ae5079368a82350aca0841b98372131a10ec21d0035256e13d827f12b550b66708c49270650b4656542784e213842a49427285e2c341538425164e0cbaa1bd401286b09341075433823250c62078365087950be13884e10a9249bca0ec00b0b5d49be20f941c973343ac85f8b63830a3b9221bd2a11f263bb438982790d2a0c945cc840f16c610da5cdd26f14f92e665cc8b9a96c716142a78eed04f20d7c192836509a22d8a192c32516e550b6268854506ca3682a14c5790e261a54553840f086e0d9454a537989a24de2a13d42709c2114c44e84c7034650a2a15c18903063afaa14cb0d04e200c4212924f073e041aa13c4ff04e213842a4858f1bee507e252941ea84b0dec901541f8b1e137c2a482710562507aa11c4252312006c05383a2a843324c5528ad9156a2b3c9bd8a92a83f09c42a484df0b1e16bc2018423282b408c9b7c4e7281530e6a0a8c3926dd5076211842ea8372e0c5ba82bd16c9506652d8a59057a295aa0bcaa7156e0af454a4fc18af22b447e08ab6a6cf14f411c4af984f209ec57c4bb5976a2ee45e983cb17d92ed69b383d1079a2ed2a0acc49195a0f2c66c4c3987a20f3461c538f84f2095a405c2751015447e88f938ea82343646fa8ed096a3088c15440b1806a02c2584cb5104fe2c22331c6630e5d501e04b80990a7d06e626f82710372140c0f241b9893e055ca0384df04e215242c7817b094a140c2d781e9084a04040dc540ba822502c8ae941395262ad4552937b159d502e54a940b15a1504656c8f9315b506e625483e1204609348ac81b8a81f15bc29f540d94ee29b453a8a6f26f629c2a05caa726f62ada669c99b02d6334aa04c55119754c762ba92a12639388e13c86c69afb15041dd8d7c837344747728e23211243ac885904f03723f0aa03c549280b137c138858f2803108c2d7515da2ba3932617cc2f192d4bf60d2827104c14b5e96b92fca7fb50041dd940107aa20429fdd3fd27f60f4c1de8c22a8072a44910c3c51581323e54a83c5158920de1e883dd106d1f7e64789f107ba1f7a647c3c507921f6a507ca0f07a20eec4f84a0f941e0f144f74c13a442304c1e28c8ea8032ebc1e28bcca7ff4ffc1e883bb18314ffe64583c518154ff6648883f078e30529fdc8270772210a9fccbb1160a02dc40653f79806102461553f5889636c29f9caa708122b4265cc55719714fc621193ef86561002867c24d046d432e85590cb096a433a25cc44b09714fb618e8c60a7d702dc80853e984f60a329f3c2c5273d4f962518ae4a7c7012475d53e1952e0afc54253df88122a5a35dc5590d7616d29d7d3af039533f62ac837b19fa16d29eed3dd080e102462a53dd992a104c63653db857e363297ac37725e94f6621283a28d8b1b148cb50dd8a8243729ebc40f153d1c0601b87008d771aec1d853d58a3e0fd28cdc4cf029e466a964c44b099e4b22394c54f0e510a1e2dc82870e5d364e6c98708a7a702dc7ec533586f64cd29e8c41318ed4f3e327867e9ad735ac2bc53cd88262a729e5c2c515494f262078c54a33715cc6b5d19b1ad54f1e35b8708a66b158499a53c5857e405299ac0b726694f0e16293c2a66b4cd41fa53c385822ff235fc6bf0db5330e6618ca0a78315641bd8cfd23e54d8e16283b726c54efe2068405192d4ef62518acaa77719e437153b98d321b4a9dbc20503894ed604e80d4a76713a44f353b1889612ea973c58725cd4ebe32986e4a75b05ac2425335a66a0ec29d5c6c509714ea613591e0a74f02dc06c53a58c0a1a029d1c40f15054e862128d52a73f0b04541529f813a0e4a943c3cb253d28ae9438a2aa73b03a417b52598a8649629cdc02d01614e3e9c78c090786207290cd21918360ef441153998ad216fa9cbc4e723d94e560608438a72715048895391823236229c7c3bf07b220da8fac3cb23ea474a9bdc2bd06ca0f2c9bd538d8b12161c635538b8062042a95bc365256d4e2615e8b02a42300dc90882d0a70f005400c838884bf14f412f5385881e103454b53838b0a161c67053818c1a1cb42dd478d8aa61e348e9537f857a474a9bec40f226d4b1e08c829099274b1c649537ba3ea3ff29bcc377063a4dde1e582bd06ca0e3c1a293758cba1ac29a9c2bd1ff9284e9a984d909a2284a9a9cc5309a627f2949d29326a626e29b9c01100320b42649cc93081e10146254c93989a10246494ce58a2a2c0a228c54908a233929b8cbf7081e3032666c5871999))))) (q (q (q (ReplayFast.packedGroup 6 0x278c1a293a9104250f24e9c27924bd228626c84d3178d0d16229834524de138445089d3068a208465c89e394fe29a413c940b0cfa46442dc8ac293a7274c270845308f60d149378c9304d6278a4e9c82124de0d1465c89d31b761c8c38a8687215609e49b589451ece24f2855ca5914c23d9e2a084d926f9324e9378c929b770ae4410926f068a274c391870b1b760c549b7889c9eaf13645374dbb94ee1a5c5378a6d081e36ea65cc2cd0596279a4e9c45309c2274c450c47b1142278e65c935893a7324c13587230e22196c15c89e30e5209e44e94c938b1e2c4a4f3c21f2675278e4ee89db13ce278c8bf89de97a7064c5e9443784f24daa1a2c34519263d5c9c18821146a3d9c9d4926f086e10041b98ab5154a2c0c7e4c2bd15253d9e7b393c9193d3d9e20693d09d9b138476643459eae368a0cec365081a4ddc1a2851903393d5e7b390cb1d9e078467a4ecf88a63d5c7674f67a4de22862c784e10a9222827abc4e108f600d42708fc924f13a3e74791091ed606ec8594e8f9d1e06d40df8f669d1f3d5c0db90aa937f09ec13c89be999f3a3c189443d881a10f2649c5790e161ab464994172881324e64984e126de50b21d6c4e10a920eb2661c27514a5324e4108212886f324c24f843697c705ac5f14b93849644ea21bccc3281a333c13c8437146a2e0ca0d92cd1725504e1028190a7ff140c44e53f18a064fb68d6889c9043056c137882108460422410c15b104210949bc53bf826e06ba9bcc26f02114dbe2738f92a6b32c349bc507995b22de483c512d9dca43ac88e8187129d20861378d5f104143fe27084530a06131a410c82103c233d4865c15b0205078600a81e0996332c49f68cbc9dff43fc77f818722594246975803302052086137815b1042042282bc2a70035411e586889c96c3411c5b083d116f5411e1e693be971f2e442748b8e9fbf0cbc22a8fc9854e11ea410c26f10420a5a667d159199e28a48898ad8999f3bb4a094821a04613840ad826f144a107c4108b0d22b2100c7e48ecf199a28dc8868cce9f93107c201936f09c2056c1378a25083e2c34201889d1f922b64514915922253f268ac904728253b3e270845328723b36008801924f117fe2ff8fab1cee031c7c44b0da4fe0ca2512c21103d917fe14f8e8d019a3f7a14fc0c101863aa20ebd09121ee3bdc8928fc90bfe415a0adc1d7053e2894718801d02b528960eb829f104331ec12442b3849238c214fc1d7053e1524270826f084a4d6214fc1d704de03ac1598b0d083e108c080829f1abe007214fc4e108f6115422b84531abe0cbc20181af22b20a2414c850320660a7c61c942b1d9a4da214fc3eb053e3b3c6669159104228dc886943a904345648238ad9287e282c5128821142941e64c6944d133d411e94991129d9f411c76790d720f23edc377c1850ddd40fea1f89ba853f42ac85390cb1f5e40fc14f90c4961b138413785490b5e14cc23d8b0d00154dee25a819aa6b316bc986c58f25af16447e9c32d001530be13781068567075c1378d5f289d077e159832883af30bc0eb8425284e13842a48fd3074e077c29c847a9fa703fca1b41df805e15240eb8425284e0e9c29a81df00d53f0621293589b3b46249ac4c2f8a92509c0eb84e1185e0fa421283a119c314d42d74cb986fe4d621d6d41d075a16ba617c1d7084a509c07f8b2787d20ea2410d37b13f1075e593859309c21524135940120462c9c2c984e10a9209aca008371164e509c0ad92fd0b2613842a4826b2802127c0eb847b0a76115422b83e11042098c0e88d27049a34346fa8974904301942c9826b280209348a191531a1a208408086d6904342247728fc3003603347e088291036208c40e8821066236720ebcb27284e056c0eb826b04c12de6772911d030e43aa0adc4e104d64ea4229847b005e04e40ad4b279fa61384a138b2716f201ac017847b08a6456424f8cb919c228dc57792d7199a30bc306870b0aea14549868551234e3372670c4e1284e2c9c5bc806b005e11ec22993fb284e2c9c7e98b791972127c035802d25421c248c8915927fe304c50792d509a6093489b904b080e20f265cc42309c201ac009802f065611ec29c840097a7139c2634b799fa62c9ca13849f09c2505423d845508a64fc45bc8aef146e4b5c666915922192de69f88ccd22b22de451a8b9b14fe4f745e985d09737414465c4b799dda45749d98b7904f22e6a5bcc541064a1364889841308122de25e9d3dd17a609e4670941b16054fc629c93f0a82b2c9ca274fd3964e513ca139451282a3f4c270847b0a72107c9f75451964e509c270845308f6513e017806aa87750ec51c525fa6d6497aa06cc9328195056593821319261384a0a942d86e2143a661cc391986333451b935515dd508613c828ea81726ec9b5894ca6f3114c270930f899604dca1c4fd3964e509c2708fd2a5eb43cc8908ef1211e4c3c80b4ecd9826134c89b429f811e0a7a66ccecd1d3d2c9e270854904e22c9c66c940125d3163c2c8832f0015336666c845308ae2c9c03292e9085d3f0620f8fc099b3408c270942708f6075c0dc8157164e019424f8cd925d3107c00d8fc1870e4fba66cccd92841338697a92e899b3324c02d944f19263f024b9c18712e5325697a92e919292c9e13884e10a9250dc811854909c2509c24f845508f6) (ReplayFast.packedGroup 6 0xd441b54161806e0582a0fc4111b110a1e1e08286a83b105404f8392a837154427485b49b9314e46e48400a3e702ec11846a18d4247ca9efc59127bd50668c483a08d4b139c35254178cca1cc2a0ac40b0c1950362a08417226d49be22586510cee49bc2334d5f84da357a886c541082e4432a05c4e31b7d497e1dd925f0e452006010808f01da01fc0728801009904fe09f82f7273a006411a817ca813023c072438d80420e329fec453098d4fce27c84c68d231ab434853df883e1bf29e8c0c71fdd4ece27191bca76311642e3537f844a09226a6c5591a9a16e29bece0528414cee298933aa6ef103c306537181120a429b6c4c306554da60cb84bc812b02540468390a6a3135486e5347883a36fa9a1c58b21b949f610b822c9b27364c7a4411d80fe047493e804ca64f10948ed52f1881a0f3492252d99d7e120476f4d419a8215ca966c21704ea08b2937d24d0292064c0f2525f8e161ab47134f879f0e11ea2e3c4df0b8d324e26d8c928973133c25c525b883e1002926c4cf276148a62c68b12a44f130c9144db3899e36ca81ec26920792ea62c28ba896ab10745aa46e1818a1b82908c03d2499019e1a88066a3eb0c1c012804ca25b150c978509188121712056c03523a202b2710c3e71c4141e61bd80e107e93e8e17191489eaf104c9bf4ecf806a0b426cec0ed0662426a684c40906bd192e32585749873099c14b4c13822a104421c4bb59f863b9406190109737131c8cf849c96c310348fa4a35a6a24c9a50fc2790ba1278e20392cc904309e452b4801a46e1752373c54f173502f613780bc875b09e440041b9a6e210342098bfc82b7103c86e4145828a09c441084e10a9209340ad820f2801056e0a2815b04e2287c1d68ecf02ae06e40ac84251b390eb60a282710372109416583ac8b97109484841b9893e2084126814504e213842a48fa3104209340a282710366056c27080eb083e108c4f18a3502ae06e47ab81cd1a360cb410083eb0a061b9c5da8c3926d22d842a785ca8373107c2118a3509c2114c0dc941f1a1250b251ac27109c23b3c8d68a3493c7108c1f58821083e100c126814504e2056c27092fd065a484491381e91a4e304c4f1936920f1304e1f58c392259278e1f5824d22b2496c6099273226e13444f1525ba29e3dd45bc9143067624f2913c145244e4bf420f832d1042108c1f5824d0366056c07581cd1a36140c81186e7a216453c8758f751dca45540fa812f096a1b9a913d211028a09c4270936d08f548460ad91d10162040a865d0e1030a3b6a848c4e124b528d651a92cf20a3115c7664f57836207a2767c4e103d611ec22b8453036135f68289408946b507c44e4145893e05124f1c82b064b0f6c62641458a9213840ad882124de278c0a283251f924ddc51a8da31eae2bba0a2c32527f60512192c145191e278c214854909c2056c410926f028a278c7678fc9219642441928d7c9973250c18e893c971f065c0e243258a823bb48ae8279064a32e489b8409171d35f67cb8d7ca12329ec9a194029d9f152427089e31f920514410815b1d9e283c9fe90911826134c913509189c2114c23d915d09ce42442634ecf8a9213844f18fc9028a20840ad92111d9e304c50784d327fa489e2a091371dda457413c84e9064a104c5bf4ecf89c215247e48ecf020538361ea83d10fd5382e96c93df1555278e0a289e315de28ce9a38ada93c7287c41089e31082051250fd26f02b609ac0844145893e05121a2ce0b1d3e383473741458a9213841a28fc9028a2bbc4de8a330a9213841a28fc9028a287c51b8ba915de274c6d1926f1aa5488e024830e93a715049f9910c828b20841a28a1f1b4605142a484e11f9249bc4e98a351eaf354c53f8a6904f22b3c5738aa515d60c7491149d390420d1450f8da3028a15242708fc924de4ecc6a987230e2a1a1c38491911eae274c2a08cb9222629642048a5e8147489c0514f578a8222848898a75081229ba6bec9d7268627520a2c3451042287c27085491f9235f44dd915914fe29a413c8ab515ce2a945758413028935f650f83451042153c2b987150d0e1c248c885410b0a15242708fc92526444c92f8d7d13a63d5a6bec9ad135635f44d74fc98b2609aca004a1fa6fa3f241a284e10a92163ca00826b282e287c57753c985c632fa50fca1f14674564535858b154e13648868413156d287e5068a17146627ec20992070e161ab48e98a1e9f933f249bec34524de056c9bbc429219519f633e919123e54a7e13c8728a4f30d748bd50cb89c215242c7940104d6114c9ac847b235a22742808445073e040a7e4c34509c215242c7940104d620840ad90cb24f22a947e48ab4a4f34a8438a868724f24a7ca0c827926d64dbe49f893b057a24f294fca7114de0af45365279935a26ac15e89a8a197456413590cb22b216144dd8a7f156a29a4552894d04f2136420991a8a19709ac95087150d0e432c950870b0d5a26b4855929f0205432e7ab90cb24be09e49b5893f082624f292fca5b08262962884c1b50519432e39187150d0e444c26c893d086e29627abcf5714e2104c5374f579eae444a855c9ad082626aa6ddc40f15b52ea62c5858717510d161a28dbb15dd3d9e2c58a6a9b7750a456d4345893e0d1265cc4d909a62dca5b6c405081e2db2649c4f7098d0d161a293a91042)) (q (ReplayFast.packedGroup 6 0x40cc2634e9388221832745c2c51b653a262a887f89cf34f2c55a4ddd8602377273ac5470a960f9a739c94515a6053c4d94e71829e26b2702c54b0fe238141ea8aa89cd311246a84e0f810647d2702c547158536d62a38a929b2f133c9734c9b8a92152c9f08aae8c97155432542d58a92152c16a483d99360f6c41e40a383e6020414580a29b27157c9d64d6388b213f42634d5784ea461c146819324e934c618a810c99e3152c649c27105612fc60a78ea495e32bc46c04b579d720c0c86346ff80221bfa5a8c02d0036029c0374b0f8292467232bc4fd0c69173e13f85550412173c950420982d649f20a8c08103de04ac01181b50312082432b815085b70064008826b269d028e051818905b51f6e2a58591083a16ba3dfc55323b11d0e21294188e3f153c68246bf880e0ddc22582c5203e0c7435f47179b6a0f4498c469b806a0e82314c27f042e095a2f2c37b1ac5049e22c8c92824b179409281268c4f06fc03d91c28c4310941d3461f89ee04322fcc5a70b4a041a2f2c0f5024d11e607a80ed1e610ece297936686432fc45ab827f161d0c5e2af816b259909567028d9684a7151420a860c832b065478c416182c23c32115cf1f1f3603bc7d541959f4a03bc7ca41619f1a03bc7cf41279e8e03b479a412581e640b2090c14f15c1038e525814f1345028e0118f8e807b008c026401f81460e7c0928421003e37342a5826f088a022c5a88298803f028c1cf81251b9a108401e82890862152c00f81b3092a139407186b90635038e03c8029032a017a045ce0f01a6031c808401f803e00f443e401f81460e7c0928421088a00f4218854b01164aec00f408b9b9a00d403c8289000e2d4413380ab002a022c12a81210c4248dc071812703523b2c1298eda824f012418b401f82c20a24218801f024e08ac18dc31b01a64f42115c079045606562f286250241007e01a8079051236fc05580150242188431385e10b9208ac1d981a90642007a0b0c195018e032476c401f82c2007c069871f1ffd0ece02481e106373aec0648e7c82c305847574317803e034c38f9010850b0c0c85841bd82fe05ec11a920a824b00f409287b4832b401474083032001049e01a84790e2d0496210805b26f102ee04880ba823b501c05540bd81220392052c1430351028e05e80a5019e17fc05e8079007a0e2c218828901460474221828908623a2c01380790242188491b85e100c20cd474491ad07da1a6c73c40a580f200f405e8027071610c414480a4823b0e2c218828900f202f4013803d019a029609286230bf2029205ec03d0842047422283df024e065495d805b017a0a143da419580f200f408e92bb1ce239d41a9828908620484314863906da39d419a8e73085246b2093c44525760ed402d80bd00f20a2421887b9118a23440938e751ce20d4c09081bd0c51049e2a9874300f2014c21880c70242187c09385530e523e4c39181ff0e121a2435b835b0765049e4698427118e0dec6c9411d80b602f401e8127032a007c144831708863e24069811c862f031c08e4195888639dc73380c90f71049e95d807900b602f401e8053051210c43ed81210c46188430f92370bc234c4738801f00c2017c0d9803b0842110c1d18b011f9a3e0c0ef80d319e202447e587bf049e0c6c18b800d0d12049c0ca81a91f6934c6020828900f200f421887db0242188491b861f00b602f40298443160246b469883031f8e3f3c7c4835719e20a0413e86889a6339dc73380c907561ef23edd2bb1cd23e5418184431f350c860db81ef04110aae15582d282c311dc0b042dba362082212acd571d2e031c7ea403d84aa00f4091c50d053500f63ed825501ea03bc221803d25763e5473483031f3500f6218828901d603bc3ed82550886152c210832116a234c401e82db1aae048a16dd2bb20b5048e0778079051210c416d862302450b6e23b82cb24f60bbc749403d806a0b6c23b80ab011600f2698c0350b3f0b4c00b80aa807b34c401e80c701923a5a01ec07900a634c401e81230c46189493d925101763a4c1d582df20a641340f9859e9d273a4c81d9049003e3e3e0c4804a9a6339e47ea83031fa12d4614980068fb71f6c2d5829904aa1f6c2d5859d0842152c00347db96a20e7c14484310fb603bc6ab8d308fb71084077854b064212543ed4dff803e01326abc0d3019239e2698c0791d2e3f5400f80c728792d4612a8b51088641523edc81b00ba1f6a5a8c07901ea03bc1448431072a39a47cd801f01a650f212ac421088a0f7c1cf825501ea4aec077943b15250a160638dff06023e0a12ac0f5084211141cf825507be4aec2a58b511aae16bc07a80ef00f2016c02982891f2a3e647c8804106a60a4c7c78d3103e6167c97f937f0509355e5a88421088a0e7c07a80f901de355c21591c1099a108498d8444a87b01342ec8625024550ee7ca8f99060239a2a1bc21704b12d462108445076a03e42c2854f16a213341af4b5196a203d42108445073e0ed495d854b04aa3e4c273850f0e4a3d725a8c0f5084211141cf8255076a03e42a59393099a12544d4805d150524b64c0805d1259243602b80551e65028e04680a28183006400b8b508147030407a80270146048a3e0c90d0f82046445c542b827a05e2a14d0331a3611ea9fec4dd27f90416271810484170204105804ea84f) (q (ReplayFast.packedGroup 6 0x17e64df83071df50aae26d889d05561312045c08b0bf127ae1bf854f16020e9c1da82b91e61276626c9282938f09fc10b80b7079235224e0c1970c5120261dd862a8e1f137c678462f87d20e8a315c375058a104c1c745f789c61f6a2fac4df034a132a158c26b0b26152c15845db8a7614b411c43ad875a18ac13d827f101117261378298895b01ac009832a8923124417a404f830a04a4011804f02a618bc2ed436988a611ea172c2a50e1d09960d88de7035504fe6f38e1704c904f61aa81ff24c9020603f80d3009900f6729803d01023c7409f8f19060e04f201ec0811e3a00f409f89c0807b394c01e80551e0d00f601e8f0d0b923c844f582e4863318e41b442e58b923c840408f1d06320b9401e8f0d095a061c4ec45c981023c7418c813f1e3200f4786803f138e07f4932927b23ea04f218cc0871e110b9623e813f05ea3c6209fcf0501023c741a9803d1e1a3c240438f151e0e33b40fd822900aa48440638e528103394c78a8f05138e00f47868081030e2832040c03d1e1a0c640408a0c827b4aec78b4075828606c2025c49902f500f67828f091ca600f403f80c700ea3c842fa8135027a3c2c78780230096176c2e482e51e2901d672980c7027e008c03a8f0a827f271c01e807f027e17dc783403d9e0a394c01e80c71e1128362868f10807b3c1401e8f0885cb0b944ec49c79e12031c78241f988420e9a09fc22528563c3c0fc805702f204d4785817f1ca648f41ad84991e3100f6729807f1e2a00ec09f8225242e50ac0bf8f0b1e1e126424981891e323c84788835b138e49ec01e83010a1a3c7209fce5300fe3c546928d2300ea3c2c0c48f111e26140c7908a0d1e32126409f4a0d83fe0d6c7838ced00aa484203ace5300fe04d46ec8d1b1e3211f42498f2106b601d46738f1693d707c44ecc5031e2127260f98688938f015c0fb926493830d441aa8f191e363c842488b4a809f020c0274489891e12224dfc9bf1dee0c048b749bf85f20bf4780413b8b0e04ea4b1c3dd07ae20e23f0c7e112b71364418486189ae1354506481989aa1f72405c3d507b63262092c1251aed0c861908ba504ea2d22403c27b04f22bf2365c32104f609e457f46338c6627044e4827f13d518ce4df89c704ea2762315c3ad101620621d6c3ad100d17e68448e9f01963f622f1d18b168d169e06580d101a63dfa1b7cde31bb60d0c69942ed85da06ec0da8f2685db3c8c0db8fe683b71f64435809f135904ee2c4858b1721037600c81411d9a0b5a001c00310c100161a9843505fe0dba001c5470422093400280030a9608449cd8db71aca03342fc40058422037409d8005042206cc0ed86ca800b18ac041813b09c6169c00280230a8e152c10881b3049a03740ed805f0bc6498c93d804f030a37b42818d0b0932389423e8e1b06aa36d417683c91c41076e2a3824d0a9603ac05781db1ac918ae2a38211049a38620edc0f51b6d04ee00285490a8e152c0d9850d0a06129c23e813b1c9e076c6fc84990bc339142efc2fd12c5076e0c28de10c6618ac68b413b8a8e152c108830b049a388206ec547049a34f2002c211000a01fc03b8dad256a34ba002c5490a8e138c28680050276140c25380dd03b6376c6f182d51bb903762a4854b01ba0b3c6ed40dd8a4a06cc0e687d1098e38f47018e41060207e471c80dd093249842ef8df31c764a14097937a82770014001854b042206cc4ad85e1027636f46a18d9f0d9603ac07a80b31ad104ee0e6813b0a92152c01b82d6800b00144adc21103b617862a39232800b08442868d83004a000c2d285a70a9600146a78d33060e07346cf813b009a177431c85e11a960ca41f68d29021220040598d228bc30cc4a134005800615242a382110366001418382fd094e140c6f18e4f1c8a11f40e68e09024e07e4930895b1c9500162a39233004a152c6cf804d0d96175407580f50bc202cc0028d709b3f152c0668cf51ac9360e2a3824d1b6d256e151833b12b5000e2a38211049a21846c18003018e36da001cd9f0a9241c46eb8861002a000a70cc50d1c39000e6c185230a5208ec70c81791bda061409480028bf3367c6db85f901da1ed26b2c547049a3592430c21110c13eee1dd8c1c86d74af41b54d0b9a4e346c0f54963859e38f2430c547049a342a09dc019002604ea42bc2d507ce38fa401c2cf1a850b5601882d48fa315242a582ce81bb350c71c926101ba0cd471d43ad875a200a3e5d2c511211ec63d887cb0232044442b47cb92c6043c43047b18fa21f2c08a87b097ab05ec11f48e797aa239c1e988c497ab0f1c1de88c295e709ec5794b8b96662e1413a8bd4967b2e2c59e827517bd3ed626c81c89f4b0dec1d74cfd81c233f27cfd3a315153e6e26a89ec9f2b0fec8d64c51882a105c628439186ea0eec1c84d2ba31647948c3422b9a5608aa78fc4231e3d095612a8da69f170c7426893ab07e50d3e02e834e9e8b420406390089e87030c7dd4d6f9ade3e2a758cf43205203cc7ce4e5d86f60fd2728c0f31e89065672881949cb7396c7588e59036a3972758c1b703763ac27c8c41121b53b2620d8400823f03bc08f4e5b9cb63abc0df8ec89f1f006400b82229f1b138c37e4f838b0e134420b860c9e634c646d94f1f8b1a16ba110c1a50442098a765c4e5059a459275cc1a504d201a40f54e979a4e) (ReplayFast.packedGroup 6 0x50e257fc4e3259d2bc6206928688d71354235429f884a493a062c0c5053d2bb62a78d7c944b09b45124aeb903a4fea572c26723c12b7e2078da495af0a9415783a6959b150456749bf806647fa08fc079023d17e6135827103510c1618289bf06060bfc17d8ef4860b17e45668309060a3be2566d16b06163bca2fcc5f922d92b0671b9146956714b429d85332739278e15282d2902b205408881191175205692388148def103c16283cd15e10fce2a085c506be1a642898db086730f5c6e786d10da61b74386922d1b61011e30889e30d1e0ce41f940438dee38945758ac10aa6010c56b83c1008e491253ecdd703d91fee2068ce51a79011e0238a7d00861fec56b4aa3a41e15e2548d3bb22fd1fee08c87fa949f138c67849b984ea19122b0c56105c611240b58486929702dc57f42098abe0822023c04315ae2a4402383651545011e4a58aed008e2b7c2528aeb00862b5c54883d70dee4be24a5c04715be010c56b849f15ca26e4252863515d6293c4a5855102d615d438887090cca1adc54883d71582299e1718d1e9373011c56f849f15ca2b0472784e715220b8c4dc8aeb240e36a438449b99c76011e02385430dee2acc5758a6715da357c4dc84d72225299e5608ab315d62d645668a6696b310b49ae4acd89aa2a8a559c94b15822acc61c84a315ca1fec1208a4f02d602dc2bf817f1fed2ace2518ae521fa1bdc5488227154513ee27d863494cf010c56b86f721b91dde05b8776911b4a8c7a4418f82d6063a3bcc35f0ae6145c6e1477784fe085c6a64255822a095237bc04315ae103c55146bda0fa4b6c8f846ab828a129a33ec177028d191610b8d608bfb156413c867d25a1173608794208b87104c965452188264e22279c541226d11fe1e8935285cf1524715425987924faa113c543089213548dc8db0831711246d841758c121af20a5c415013e17341c8412d8a962d62049c10f231e4ac4a1040439546010c559841315220af47128aeb01262b342138aed24be2b02049c04315662a8c54882bd008e3ff434587131c4a3884575404380862a8c049888d082e152c2208e2515d61aac214842b159a0cb4576800b025a4a4c998849514ce29f4070827904b104b67128aeb08562bb45518093111a105c0239392812738945758ac10aa6152c0238aa30d563f2487e842908562b340a284090125037e1bf93150801024e56f84d506bd010e02180479c9e2b02021ce4b1c4a2bac3558d9d1c421c2435b91910e221904385850f040215044a5842908564d745668aed15820dec2a79205075e0ec41ad81ff0eee1de40238ae508fe12041738521031e062c0498227004604b491885c3008617f405c404783fe1ddc3bc847d093e13cc5488adf0dee191494080df008e06440c7814b045205d2725ce2515d63e4c2158aec9b3b389457584e71b3a11141da8e531b3a11141da8e2515d6109c27d8acd15822b941bd8e4a9b3b389457584030842108c20d843f156622345518acd06ee2b041dd8e210e161ab43608e27072246046ce83f49ca73e4c5764e4f9c4a2bac1e487fa9c973884a178a909c834a4c1af4e259522389471dc4a515bd38965608aa309462b941718449057e36c4371867912961fec6a4c3c724451aae2d484e109c62b7c55189b90d562b046a48aeb152238941ef8ab308264684358865127b6252a6a4c4e313722a8c2708adf099a38ec54883b515da2b042ac82bf2582352271dc5a91c491aae5518427159a1024560935d09c22b7c2a184cd0d562bac306870b231e1fea355c5a90d56389628384448d572a442138acd15820dec551840909c22b7c1da83df1566468435586b724064f92710cf49158117e62fc91729c3b3d1476d4e1ba116404c0638ee68c4f060c3134c8d899e135c4f441cb80ba105c8cc81ca906f150c2a28c0e903f1364749481d903a0f1441b481d903a0f241ea8c08903b20741dd881e9073447c90c8c0d10720f1c6464dbd873e4732176cdbd05da3c92059c1e1016503a67c780e89c3305ac05b82309c2f069c0a3471d806a1c72704d06f1fe6031c75f4e0388924a32393c5450e4d37ce2aa8de18a824aa21b4c4dd06d137762c582170a4135ee22385131af6131a6edc3c11e9137661db862a8b7309e42dc4dd782ba057c27192ee9b9f103c98f4801819a2002249c49302fd36a62ae86b70c8e3b5a68fc55d1a3e121a12cd2050e5a19a436093d504b125c66d4897112fd36f602d82ed1fca06fc7fc4db781d20bba6daca8d1b5b2a0c690c2c5150925c66908da9057a25c26d4cfe31a41367e4458ab1013e1fe26c1c4f90c692eee13a827f17750ce6198833907dd0e36047838c9aef042401681069ae3171428b84649ad3137c91f45f784da17da6b2c4a307d12c2e57c8b0a9443136426a8a209a9746b42654d49a63211b26a1c5690ac6129a164c3c10aa60b2269ec3cd06bd34ce6998d3d1d3a06148364d3d8312060c74d4d33a0c63a640c390609a5f138c6d44467a75e119a694c58b06bd34962f7842e83d7137c0d2826903d5348e26a84cf18d5345e5648943136241f4565464b84ea043c3254d0b8b1e47da676c4f727612e4628b919c9693154c55c4b47821e373a57fc57901aa181c3894afd802e004c055483d9556027c4424835a57e20f2417d04b176920ae415882f079a20d2506c26f052d)))) (q (q (ReplayFast.packedGroup 6 0x154c6844df187922fe2322c275023237c43224f279e4e0b4a3dfc4050f7d35ae6b580429f374b0c5474f498aa637826ecc14f20fa0814372864322f9303e27c8c0d8b8e30260d2853b04c530062c6883681cf06940734837884609ac16c8fcc847b08f4810455f813e1faa20cc10f052108f62bf900c81e303c454241b982924962078c8370abe08f454681b9084e10640788c0117f24a446104c01986230020dcce33037108f611e8a8498030edc1ba83cf25c22a0a11ec8370abe06e4213841f151a2a2c206858d16220f3c2518d7f047a171434c86af180241f44b88e94847b35fc20683cf13da4d8c4f841b98abe08f46078bf709aa109c0dc8c0d182a0f3c86e8c08984717b424e49f989b2056a11ec837047a27e454689f5204636d46118d9789aa2a0a611c3cf0b8a2c0c357851506be308a6bfc4d71f3530066008c331bb2307a618c4d5099e300a4fac4150826230211ec23d13f206e46188d7f0372408c6da89f49aff157c4fc841f0b1a138c13885af059e408c1f08db51c7d30c61e78c3d17fe30c461d84d121ba30724fcc4270abd08f62af841f059e20dc21381b920460f8411e8db51c7e342c13889f593ea135c1e78b0306ea2a1a4fac3cf13f227b44f9935113e108f626d858d187a2ffc6188c1d0aa63eec26c89f504e216bc7a48e3f0e260d0411e4419882a103446440f1a786365c61a4091842e367413a8d45051e024407880e504a2106261bcb030a2a0d7a611cc05186e376461146f788260b1437b85130a2a35fc80f4d818b8636021eac3d5200d40160c98c38987f135c26789f6973711645cd4ab38326131a35fc6bf1d4901c622680708abf157c54146bf95661b922afc6bf150901c610b855f00e11afe8088837151a38cc54482c509aa104c35f9005094630fa073c0e71ff230e27c5c4091f1540462f784a696830c745a04fbb879e18343858fbb0ae5401e2e1921ea00b0f3c73450018aa23782449c26911253ffe1668dd3074d3fc60378d35005a0e9a017c06f1a6a00bc1b4425f84d6097c92d43cf8b0a0f3c54a4e338ac6122a6cdc26b1bed354e2139022985730549e58c3c879f10b41e74c0b88a630e2340c587008518ae20e8d5288774a34915862a879f16242c38c2b09b63ffc2158c271b362ecc2cb90050d021b4c80082010a1e0d741e7828b08750f3e80286810b12161c61584db1ffe10ac6138d9b17663fc41478115118e0ac460591ed07c20f3c71950058b123ffc288870d0aea47b461650018b12161c615842b184e366c5d98ff105220454245933b118d3ffe2c4858709f230aa7fcc45d0651366e7f88ff90a62366a7fcc589085a161c2458c2a9fe3162c52b4fe589be16ba36ac5892349017e01481bb0256017c95c86d49fc710841f3494b8792252a6a0c5110a323502393c3750e4d3f6626a8f789fab09b41734d6789a2359a7e8c3751bb93f3e28487249f9b342c9d44fcb85b201aa7e3c41b1a15254620e89509f5306147f84f939cb63a3c06582ec9f1f09d488491869eff13446f04f798b124242446c3c111191bde26a86f69ed31354224928a9ecb0dd48ee4f5f87ce450a7aac39f01613d0e7a190b89e9f15942c04ba384f62e8a7a2d00722560eac8984f438902430279dc4d126a93cc62058d369e5f06247634f27806a4e2a449c59309be224c4524f258aa215544ab4f23814a132a790cd2721493c76856857f21653ac621283a88723105404f8390968336cc25ccb41097135be7588d6e9e373c6c07980ef1f513c6e01e80ed1e9d3ac675880f501da3cba559c65315653c6602980591e750ffe02a925683bf0ffc0ef4f1781c24f0278ac4d524950e1e1c3838500353c4e46a88e311ae3cfc324435586a60d541a8917082bf00bc0af4f11881e4c1a5d5c5850b162eaa0fac3e92629066e09781f503353c3e26f845f0346131a456c0cb2139228e7a18eda8dd709a40d286ea8d1b1a3445188ac9e1b099c8df4f0b89e62b62784c94f1e0f053c4de48c3882e104c4614f05958a0eec55b4ef9834a4ff2233c4d7040a053c2334a2d9df231f426c8a2c9df3135c26a8a0a8d23135c26a89aa861b0ee48e9869106193bd6138888e9de7139c5c74ed78b12162c52f4ecd81c2367274ec5431b2d2d9e5798b669ccf1a5460943f389aa0fca715c2791c55398e08c84389ca73da46be4e4f889a364a725c32909d938ee0c389709c6f03247334e2b851e4ac495047cb8f962ada6ffcdff0c451a36451868c9bff494405d48a3914637fc45f4e21825604a486b4dff84fe22526ebc83d0fe5370e3f3809f14b536963fe888f013e2ad2661ccc314d5367613a9436914709e413a88a297d70454a104815a322343a29bc53b04750c961ea83248a5316b42d5847b06d23722259cad31112045453c41f783f607dc868433f902a2fac487810f10950cce3dc88af0232232203ac5310a5214dc29e80748003136426a84d100020cfc1998f651ef2398c7af8f5503f612ca1d7c55306f615cc9e383ae8b8713542e14005810e00126bec40d25b92e3e2ac85b49567134c5c745e588121792292c525156535a62c78d689a9b11041b84d3d80ee37fa082c2110209347e07694089873136c9f946e78b621b9a576c57115d928962718a248c3f136c30f490d80a624320cec545033919262a286488dc302343704b5989b6) (ReplayFast.packedGroup 6 0x133c5784c8da4a62432629d3f50e2e2a5a44fc7d91eee1f9a3dbc89f02321eda628d11b110d312e2058a9a972f0f745cb4c2189c604b23e1c833082e1f0a60cc32b0c550b5e01a82d697df2f1c20b88ba972f0f144084845878a211245fc8bf082e2f2a5a1c1b524992ce659c89050812238259cc40b082e31aa487d339121e105c63a4b379542104c55849019202105c5cb4b29a6ca0f341e08b288b2f3cfc2cb841713e3102c62548db880a236a477c8ef18a23082474c8e911e2104c47048e9882a105c62945978b2e3cfc4748f1291db154c2aa8b368d97164c4f843218d960c8223cc04314e629744d78f77148905860b084791ca240aa46ec8dd11d92cbe2a88b3891db306447648ef98a223ba596c4e9008521965a183cd165d211e42d84d110c9202e4058846964313842a491da963b4e149e68aac91eb23d45908413165923d6207840d16390a561248294916722cc47a841311c922ce20a841718ad22c64598415082622c24becf1112fa104442d48dd882a104c46e49e5991a27945f7490fa672243a44dd2992512220244cc899163a105c44d4899882a104c44c485d90ba10546dd498389a6260a806c7f707922af24c0c11523e1218e431841713012ce62a98555167128c626c84d114613fee10885c89feb48a40a249f79506105c43e49ed9fea27b426889f69feb134c26c8c029fdb2a0c2048a889faf479431446378c6e253a480c901081223725cbc40b18cd2dbe5cb840f16dd30de61b8fcd8a320e3a794c6370b6d20ee1ee83d110753c5e53b840f14dd275e2c5858713ad27a62a98551157d228645089ab09a227a2712c42323b521764bc841710b936ee209885a8a6f14b429b4d7fa89624ca6acc40b082e31a266dca6104f229da61fc04309a22a5a61dca9909b226ba61acaa71863134402148498f82043c08a884898530454a184c2789b226a2230c461280d20de2c988369843104c46f4847908e0f3441d4c1f89aa4dda60dc41b0b5d306620b8c4e93eb162c4fa450b84de107c28593789803107420048e9881223a25ffca3527252fde2a5859106fe14fa5ddcdbb154d1f3e1e283dd0f9d23264648c311875079680780c71dc5057e0f2815f03d12e867c18f7911d1232661888c88d371a6c1d14b67945618325a6c54f080a476258dc58b2259072e26c81ca962f102c78b4b058b0a4832579c5850b0e336a4fac587174122be4578417175921b6436841713d9231e7eb8f29118d230e4fa88c317ed25ce1368d0a92df135427948cf899e49ba466ca3f112e295c13f8eec912f01c454a482584fe4c12411c823160a208c5dd8b4c90472d9c13a8af316350cce80b8ef1018e423a086cc23021901c6808833300e21afe12086350a060a6a038d011066601c42b180f18916357c5724071885a01c4078832d151a057435f40f19c664042038d0110666208c7198071144a04140d8801100d101c607890110666208c271858d04da04b425185f7151a295c2a18e3300e20cb42a593b30806416444b8a3f150e2a243f593572019208e216858d01e2293c199815d0a9610941378d0b151a0cb42c68a4f0d7f26a449d8a3f150e2a243f580431506053c05b831d1fd90cce80885630d7e0ccc245813f843204fc11f4333885a0cca406c5431aa10cce40686bf2022158c078858d02ba33ec1da83df13e238cc54689a9187e29b42a18243119e053c8328333022a208a406d0110ac61afc07884a302fe152c99880e7065a1634527842123da33ec121839d112e0d14281880d119a209244bc897118d233e1e7896f0f62507c42c46bf951a233c52b8a6d2022158c245893b1352053c10286bf1c4901c61e78bfd1866309c58b8c1b186a102418e837b00e1233e2c680f1149e2a34215887d14da2a2c08a8543079e2a0c9ab84d5283d23361da8543079e208c08a84111b1241bc74f907b099e25ca460d3210915225e46088cd112e233c46287b910b20c7405b816b1fe92ece2a5932693e3293c4f84bb1882237824f8c54b084a27c2464c4d117fd0ec63f583b11192105c54148c995262a346cb8543079e1834385918f253a17bc60f46c58d8a35621d8c3b11f3e23224f8c26b1f99232e0cb924c8763232443e80f10a96163441b8a931a12232c2aa80f10a96163416c918b14ae1c2c38486690cbe1adc1d88a6d1372461c4f8819718410ec611284f909b6109c245852d098e064c8c38bb127f20ec45d948cb919603c42a58c01147e15ac2458a9301e2152c2c682d91352295c21393f7032e30a4385918f183210245fc4c298de2493460ec4e70c69232e60e8599084e30a2464c42b247635fc46588af1ff60ccc46490130ad6091c80fc3e92111404e1e79391099e122c4674e5b8232464a6bfc58d01e2293c72d8d7f1519396e91d83cf0c1a1c2c549918f150d0bb617680cb1cb5403607093349ff723443dc83db11913f5e205841717f53ca620488c09047208c60d8b17021e4f4a1d8c37b07613a6674c841708222ff274cc8c9081e230218dc31b1d3241ac0658fd69d330c6c74c41bb9e523fa40dd8ffa9ee7409480c833120413dc67b98f71066a0cc47b64f71a27e0d0c7b84f739ee6453419d91409e4f10941d183a907023c9a803c2b91d613eee10f853e9a132a4c61ec7eb07922a1a60ecc3d104a0f2460e4c29879e30f460e8c2917fe)) (q (ReplayFast.packedGroup 6 0xeec6c048f589a64d5245bc44d09d2364a44fc4d11741215615c8cce9063454c286911c8fc7103c6f045978b32165a3e4c5ad0b563e1a3dec40f11fd1ee63dc83d7078a316a3dccbf907822ff23aec87f08122212377d27315520f045564561963a3782275c5871e2511e62c3854124b910661bf93ee8463161c6f04091846202443f58391878a1fc2187c82d078a206a13bc7bd078a1ee212cc4cf09a220c2118c09107ba30f20c7c4d11539045e13a936a8123010c04887e5031e0244118811704b215e438a86871346081420c887684b315e4385854110aa3e0c4aa41178462024478c8259275228f42bc87150d0e1c44332865b0e16193c49a875d0ebe268c51d820523e24dac0cb81c7022e046413b849f148a4d6c5268a3f09d60b8c024830f06220d0c18f42598af21c2c36e893501c63a945254231812208c42bc870b0a8221dc7c18a408463024411884d1148108c62b8809104621bbc5db88f5207508c60488231149615e43858a430b862902118c571049602440c784e304e240a446d8a4914a604642a78a41081e49120c7ca3d012311e404885550ae61c2c2a087c9046209641c885550ae61c2c2b087150d0e1c443208541031e043c7c191f11355063e435887d040a01240c7849f111515862c3891d10a61f1c269810f1be648e4205894f084e250a12cc2311272269c53684d30fd2012443d85550ae61c4c303858714e602dc06b80d901ee4d52118c7c90aaa15cc385857104961504118825907231ed47c187ec84b315542b9870b0a820e447c1857107ce096454c43918ae20f9c12c8882846308c41c884e10a9215542b987090cbe1c2c2a084210dae39447c187ed0aaa15cc3898607021e192c52b8a5d00924e9a1c8c5550ae61c2c2a088531f0624f2118c5550ae61c2432f870b0d5a08c41c88a7284631fa449c84e10a92155421086d714aa29cc10b80b70462127c2b047c98ae2092c6da8571049615c41f48a7304b21fa22e5c4d1124911e62b880910b9615242708fc90dde127c2aa85730e12197c38886650c821c2c33484790f921f8c1028f77113e295c5328049031d1f8e45b87e313aa26e450c48b7889a05ac18b848713960b8c4e747c98b9602442a484e11f9215c4377849f08f215542b9870b0cd224747bb893688f315542b987090cbe1c2c33489390fd2295423c8a7b042e3862377c4230521172e2aa85730e1619a42e593a90dde227c9d485550ae61c2c334857108f20fa46c347058152029c38246ef8b96161c8078f1726a9172e2aa85730e2a1a1c3858669012215c412585cb176e1bbc3e488b707d62de245bc9370f8e396c4a247c984e2138424f8d571fea0fac85f905115fe05f408090eb1dca2ed40c287c88ddf15c40488bb70b96092c45b8271093e3fd41f590bf20a22bfc0be810121d63b947e190890dde413a5dbc27116c710947fa45cb812215c412585cb16c60a4420183eb176e2de624f905908ee43ac5bc816b0a1a34345474b638ae2092c04885cb093e41440be829108060fac85f90eb16c62ede2c38cff09a224f245bc3eb093e416423b893921d62de40b5850d1a1a2eda2b0c16b14f50a461388ff4812315542a085730e1602447d2809105222abc2aa85730e121adc55e8f650fed0a4604885610aaa15cc384865f157a1b2c78840918ac222dc04884cf0b0e226c9aa40918aaa15cc38586dd1b660ae475284cf0b0e152c75c843108420244998904326aa102c80f829112971f1c0a787d8852315542b987150d0e043c4a58290a03f26bc8cd8940929715542b987130c0e02dc4a580d9013a06244a88942812315542b9870b0dba36cc2c384cf07160ae438a86870e26181c384865f0cd2150472893551f06102c0488a5f14ba1f9c4a880b7021e4ed275cc571049636d6628901e98a710449aa48b78aaa22dc2b9870b0dba36cc6298db49b0f15c41258258916f15542b9870b0ac21c2432f86690ae2092c45b89c727523ae444f89b9134a466c49b49c784e2138c81448b78ac215542b9870b0dba3a9438a86870e12197c33488b727523ae4739889f137204644d291f1126d22de267858726aa15542b985710496236c4e388b70fea103c3f649c78e1246446d38ac4916f02dc6c38a4e8ac329e42aa85730e16408453986ad0ac20e4643d87e9072229c22b0c5550ae61c2c36e90330a9622dc21093310aaa15cc53987110cca29b449c87e914aa15844e38a7b0bde2a0245bd021116e133c81dc58726a940862aa85730e161b74810903394f23a94815c939029e269a810c5550ae2092c8108a7909c609c42b9870b0d5a40a45398a6f101229c2814c20f0259408653c85550b0e133c809cf171bc135060cb84e92499094e04f84151a82094a807c4d309a2277266dccdb15b53e964448f83153d3c6626984d1138931469528c509e27134c74944eb889a13ac17484829e231fdc4dc8a629d734ea423c48db8b1a293a46cc4d110dd225646d88d88f6f1edc44a4e51910621ec3da89b910f1366e2c98d9a8def0f3437b43af8ab23e921c6c3c1075d04d6288838c81bb04d406e47bf87821efa6b8c0551e31189e0f886268bd7161c2f547fb879a1fea5c8c5431ae11a862c286a093b3105c4ec419d857a0672370c0210dc10e362ca8b9081a303441c649c9810a272206ec01101b936ee26f8eb895e3) (q (ReplayFast.packedGroup 6 0x16d44bb445d8ae2024412283690572117405687b726c215cc38586ad1f662fec1228f7497f7217461b8bfa9f77045459449278b32249a69ccd3912793ece2cc857101220da4122845d015a1edc9b085730e161ab415c8f75124f249c71389409eeb13744bcc3e71229249e49384d912f134e626c891c8f6f34d424984f927da109c1f087b688bb024426e836905960b3469c845d043e09cc3ed4f23a11224543d84e1786fe04b4139856f1f7534e60488369059a0b2c26e84530a9211742c7853d0a62087c1948f2288bb15c40488d3906d20b34229858f0a9211746599189281d11762b880911a720da412284530b1e152470b845c9a7302441b48d352356124c2b8824509f24fb421383e91a712e2e5c583d1079d3a167e6860c8c67105c947445d81220da469a8f75227618cc346845d00ba2a9a70bc395281d013e76d90e1227242d45fc804e9967124c70b42a98ade0aa2352c6a527f9284e7428cb314263ff450084d114452f1651b9354975b4dcc0bd896707ce3432407cbc5177e2eb47d9880e922b3b9485f8185031243ac88e85031d2d1f1647e87c5122a3ece17192229f4b14049f64f8787a23ff25c9c3e715d62e4a6bfc4d509ae2712495c69112552bd62a7858525423784385892b225a1354492445d8c661a3457a84d908b925664ac8d7f1be52e6e26d8b9a9f0b0f0c9044967835243fa495c92b09b225fa3ebd0cb2169192e3eb886912ce2564325895e9ef721a420589989eef2be41e2882292db163c4b64c918a123a3a41ac83526a925b626e8453192125ae2808304906b400441a49299d1e34344944859896e49b40cd47cd92d621644b687cd029625d27b5c53908f60e541f3493190ce261402e89309d8712c476181831da93da627c8569021b11640864d39a1d642247ba91552292413c07784810f812e760e293cf26d52e265ce8b83076e2e22330c60d0cc20c5a432c86526a911ae18e846a98db136c69c486590ca3782117c555042e08ba483cc6d120e10244714c6d882e102c6364f65829e3c4a7a8c2c51ed1287650e805d18c105060be942b028230e27a6c4f927fa341c82881a88f6f3dd48758fc321121ec407a87b702d61f02659ca1309b2134c7fe8c6a909732cc1e4884a9e7f112c9b44f3785c6209a652d3c918913246154847a982b324465282e318293cbe9a48ec898572c2461546fb8a861bea313c56b047513b672582a709d905be313816e9e57162c2c38ba69e330fa458044c9898e3fe42644ea19b7600b40f54e858a820d7c2b9889f91d23cfc385870d113d39967a88f6b1cca3d847968f851ef537de84e91051e06409c8988f8522d136d68d684c485530aa47d94c87990e317c470809316e5351620b8226945f21845174ca38a263c4a63fc449090913f627e939890cb15442aa886498fb085c13a8d44922304640878910989f13542cd4bed89aa135c5014a2f98fe13645174b4f9442319a4eec4d509ae277245ec5431cd1205e40b8bed11792cf66228c05063a30b20a3c453028e36d2069c41325c5032e2738dae8193032c06980c91d09032e75080cb1fb52c1e4598f1911611176a068af485ef2d2c17b801908b91de6288877895eb2bd413f827b169d2bd657a8279160d0e1620f8385064e1002585c5911bed117622e8b5895f32cf4585827f15f22d4a5c5c5850b12325a508ca1109aa135c4fe4b099e5631f46514a11942213646274af797162c2413c827b15ed31f615e82c118f93cae15f82c118a9256e26b895a97db04440878bec9e3309ec44c4c1b8b22306a632c40b082231922b2c56507d13c4e2a19254902721244094f11864e3b22260c4c1237d3b06270847a9147228c8044c9999320af46384eb9857e0b046264e5b88ee129a003c007088939561cf80ac82c305847214bb7976e267a318ce11030a18c2494c8511252314c4984cf7a04a33dc7464e51884a0b3a717d33700152e6e27b8b9a9adf138422b847a92d325a44ba8859281a25da0b0cd6f030a05826c3c417225935665fc8d86892750ac24993fc99fb33f46164ac19ab23afa3e7c7cf1581125621084949c333d3447b4e139d860bec7604db586d2415c2764d87a2923cdc7724d59a1ca0c048744d0d9a1a384c75d81872165343686f8f2f214d333e75d90cd0602432265ad0b9060242f261ecc3d1d8d31a676390f90602440a62cd119222e0bf47684c4b965e0d7a61ed0f705fa43e25fdd393131d12e625c8ea495831f541e3899092072b044818e551dc52fe65fc8ee305fe3b7a5fcc3031e552ede4c2831d132d23de47b914281af012406b4ba185f23a72484c843196a044447d49039c5e0be476e48f79dca0bf48a448df8a8a182c32882c108ca146c581430d857a0c3246bd1eb1d5122fe15e82e3061922e62c8841f05cd22d64638ba1117222d445f8bf923c6102c47248bf98b2102c46b48b98812105c48488f723c6240a45acd5911bd22be45f88af176e105c45a91e311712fe66378bfb23c631a25dbcbcb177e2ed65d691e3178927c63f684090fe5227e44f89f111a921c6438841713f91d763ae8417189521ce5da8417081221ca5dac86f081628025d0c5531692102c20488d697230dfc20c82a708012de62a78ac496530f5ca1891d5231928665949354920b102448249cb8aea1c2c38686dd172126e62c58de091ff) (ReplayFast.packedGroup 6 0xd3c1b28a4886f313646e789b2827b155409e85750e161ab40dd889b009e0de41b482b90f7a121c8e98c3a89d726dc26c8aa0890f309c5414379827a127c0dd905102fa013c2b892930086084426884eb127904f60dd889b0aaa04f437785730e161ab41bc8369057230da1bcc1bb027a1bbc44d8222827b06ec44d813d10fe155470685730e161ab443e82bd23a6220a09ec1bb1136155409e83690c961efc1e884f3152904f62aa8e0d0ae61c2c35685b5009e06ec44d8e0d0aaa15cc38586ad0e221994384865f0d2e010c24f84e10a921f241bc8e4f09ce04f42d08d4d237904f609e89ab13523d5c4d7437995422a3c7ab8abe827b13840b5844d1c9e121c2738041027a0ae423d83678a5a16fa09ece27071e0e4c54c8a870ed6147c1bc809f069e08b48f9836724a204f23e4c1bb113638342aa87bf8ae61c2c3569393154e2a547ab8ac48f7b067c51247b991b221d2325c45309c213e42628427235918ee1e8838e8b970f3462945b5927624f47ab8940844740ec02141bb8446013c2b881bb020a0844a1584eb849237d20ddc1bb0446013c4a2893b127a0d942fb89430f7e2502111c1bb09d6013c2a484e1093e1ee431d822309b21ef22c1c2670fb513ae2e581bb009e4c0c2da84eb135226cc4d5857906ca1c4432d881f037613ac4d985790e22196c4d489ab06ca268c2da85cb009e15242669293093e163c1b484932356192c4db850d073605ac3928ac089d716d42e581bb009e15043e485790e161c4432d84eb148228fc43b84d906ca160c74944eb8376172c2da87c90af21c4432d870b2606013c3eb898f09d60d9440fd3550b0713842a485830b0e010c1b4864b0a1a0e6c3928e1e8faf172c2da804f0a92133494984d9093e163c1b4849323562a0c550850d02d631a4560839b0e491f265248a8b0aaa15cc3888709093e199435b8ad5157605ac53345cb83761f242e5804f093e13842a482230f7b15449818541253a3784385870d079e0f5c3de47c9809e06ec2e587c92606268c2aa8d291bfa26923e4c5cb0376263c0dd85cb009e13842a485410af21c2c38687bd0f9213ae981854110fe34dc275939314b2010c2478aa68f9315042a4804f037613842e585790e161c343de87130d2a373a3ded303153a34dc7bc8a61268e2b1a2e5c1bb0b9618ec26c87b88c970da424988548b9715e4388865b093e16d40dd804f25260da4249802f0572172c4d489b3135626dc8bf89ae8b974a4c1b4849f09c2152426c8aa114822a0c0b585cb1b7e0e6c85381c11ec1172e24f8aa114b2173c55385cb153118ee4d483d71365172e1b48c6d057249e22dac04f0376127c79284f48adf211c2b785cb125d15be2ca881f130513d64be89451a7224ec1eb84f31bc234a44a78587126e010c247c2671181122640f893c837710840278549037609b427282e71836163c114cfdf001506ee24f848900da013c247857109c215242108dbf02fe0924107850d0a06111421587d705ea0ed47b593610ae615bc38480a523224ff402184f51c12386c1a292430e3a06ec4818229147d13d63fc941b0ffd123e69c8853127a5034215894e8913127c24484210ae209241078b131ade1f24760817d2436149422e4489859634d42b8824905e605fc22ecdf5127624744a48853128224f402e82e31edd0d6e57e8c18864313cc9aa858b12bd0aa69ba928e848f105c4824223951e0f5c56a41818e1a3de438585871f061ef43064129a71a3194306404f830220740c083b5025202441b4845d02e206cc229858f0a92118c2b88f77048a124c1238b010c5617b424f856f17ee501c1118f0f0a02013a123c091092615c4122812903020da422e81711eee06cc231849f1f4a46ac02741818ae2024422e812906d205c415c9107030215cc38586ad17262c1c57b8e2715f107ae9b982d1070e3c420c0c129220e06042b8809108ba0da40b88245093e46ac123839f03d63c62123d13b229207f657c882305c60c820f5c0910b1e137409685710ae61c248c88493048a0da422e812902e207ac9fe81cf0886143a0f5c4e70a0637d42da4181825202441b4845d02e215c4229858f0a9206049b991d1044625b4154848f27d9060604883690596392c04883690596114c22e8ecb0252068c0c0842f0122006c8c484530b1e15242b89055280e025c2b784890c9506062b883e9012211741b48129220e15c40b884dd0b1e091c2b9870923223e940968493039e37d428784e70b6904a609489590ae2354c5fc41719b7600c40f54129812213f4048895906d24dcc0c084dd23562fe42d884a90ae213e4213824507c242fc875914922aa2454094835b02e207f4240863b09e92fe604883690f6e02425c5cb691c4e2daa4acc42d12b1263e1e78e9926a925660488369059613e4325c3291139117624f845c8b6b3ca4325445d8122124c2b8824508ba0ed42da89591aa6263c811841b12ee37d24c7c57110ba34e4279896907a2263a4bbc50d0889256622e85b501220da43db8b8b27e2124c2b8824512ee37d442e84f312b125de048836927e2124c2b882451bea34e22dac45d0b6a21023dbc4f927d916d60488369059a0b2c22e84dd08a646ac2498571048a163c2a4812d04e6087c65991890a7e15342ba8709232216d42138e168b6b0da47d293f127da2fe46fa84e709f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c2b8836926e604ae1268038822f12c47618eb6803f14e438286208003007c4208000803f10ac000801f108100f63158b55054e306200fc03d003e108400083b512ed007e2b881451abe0004027801f18f61f7c07b84d902de105c03681ad09e60bb44228828807b15c45758001809e00f40aa8000807b1f5c01e410b884a02a4085403d893e00041088001009e055400f8001009e045c01e812b040215c40a883e92356051a095c4e10a920a4c3ed832d199a002c2d784031c82153c5e2403d809e000408b8421003e00f42a484e11b7e04ac0a8403d852600f20a3d1491dca06bc1808830822f0004108804f022e051c270905108f605ec2ed4151852e16ac23d94290bb5051e08b804f1d8214b429985490a7206f429d823e822f051c08b8001009e007c0aa8ba911d64a4c41a4147828e4dcc01c804e828f4dcc05682b9022e0004149806d003e013c2a484e1183604ec0bd814702a20556281863482a32ba481b8150822f007c0278dc720a206aa000c49f0001026e1ad89508053086c33e40018ae200a408b8d5f00020a6a03dc5371d8100060278029003e15242b88da3013631ec0d681550b1a18ac09d83e906e201b4747800100f606f40bd83991add000674789291a1a00044924155803e026c0278c7b035a368c014857100da18ac0aa41af93da263a0aac3e915da3a3c0aa409b885600a42708549084236fc00f81af1d82115460c809a835f138401484210a92007c6df812b8256026a0aacba910e64a4c6f0412b88422e4204dd29315da2ea43ae8de080f708ac2ff87b2807b138409687db045100a62e48d5f005100e60bd82368053013c63d857100720fac00f9051035e0a2403680af08c63a3c0ed803d1f5e3edc7dc8029025607bc03d820d0cb218b40aa40398ae20c3c2708277003e06ec027847b08ae31ec0d780af0072003c037809a807306ec057847b08aa115c0368039003506ee2b881bb061f09bc1bc41bb837609de1368298837734d40569373003e013c04d8c7b035d026e144857107ce026a0a8d44302c222420a3c54f0e461c2c3568a1281373a3c0ed8fb91cee3ebc0a88fb6803f007c420801f009e360c217836901360b2c02782cd043a163c1bf8451083a13742a481470e4a140c74b8236828f15c41b4809b0596013c166821d0b1e0dfc22881bb0bee114c5fb854d003e0fa478c80ab002a05ec68684f48137026c00f86ee8137357c24f8369009e15c400f83eb26e605ec6c1809b0ae21ef41b482b912ce3434190409b98f6013a00fc04f003e026c2c784dd0a92125471287df1b0603dc0a38235882e05be13b83dd079223120a3c4d909e6323a07bc30f07ba37c204dc81d003f0da400f84dd08a610a414d85031b69007e0278d8306d20d3c26e85490b1e108439284531c4a12540178dbf0572127c57685730e161c44360865b003e3e948d684450a1e132c72a84e7233e457404d899910d2257c4c9837b01c23dec1fa409b82c21f14469401f809e114c1a7858f06d20b34165821d09ba152421087251c4a1254017822506fe2fdc11a80f7003e395404d401f9a1a399497a801f20e641ac0b7907e81ef013c229834f06d20b34165821d17ee08d41bf858f093e2bb42b987110cb61c2c34b84dd0a9210843928e25092a00bc15c8571015610040a383150986143c1ae84eb0b3203dc431896922f6217c20b897a81ef166415c8d33003e00f41a480f710fd13ae57685730e22196c3858697057213ac2b0801f1a6624cc434805d130d15861a38aa689d70ae427984eb003e34cc69c44eb868e13ac243917b15310d3e6af84dd20a2013c6c1858f0a9238941b482b90ae20d3c1338561064321742bc83210e161ab4493456186d2127c5d6434f89ba15242298c1b18f646b45ac4291a6ee24f208bc26f16c5013e3258291009e045c2b88b6304d609c45208a3b13462924522858b13f10a46027829101223fec2da8291852215c42b0804e8523013c2b8841f052215c43de804e822f013c08b834f0f933fec048434f8ae2013c1a7856186d21edc0a2434f8ae2013c08b8271083e3fd208bc04f022e02441a7826f0ae22d8a1a7c1170c96013c9d48555252643f42b04117903e0d3c26e864b022e013c2b887bd18160ac40c988410f91207e02787d78ae205123e4c9391a5624da3dfc21704b9192e027857106f209bc04883690c9605123dec4e10a920da40a287b71b363d3208bc04f022e0244137857116c6045c0488d5f022e16d624f8571009e02441378379163a4a4c021858710c90de627085491e3e051208bc571069e0914249836909ba163c2aa804f093e05148d585b5149e0ac43db8427108215d438987150d2a1a1c1bc87bd0f7e26ac537811714b11efe6e7840f079e312a3deca771366045c530437989d6121c0b5837921ca0b8c54c45b58ae2137424f881d12f10d3e0278571037709bc229836909ba15240a28b0b09f236d209ec5871efd013e0dd813d1486013c0dd881c846308c4021404f809e06ec09e889b152e010c2688222809f127c0dd813d20a205f4027857106d21ef469a893f1562220454b89ad02d601741248f5a827b04f41a783d1147d0d3e09e8a41069e010c26881bb1132088a1a7c49f027a29342a88877148206ec44c804f06d20ae43de8a3f13460f4426c857327261c2c52986970c96) (ReplayFast.packedGroup 6 0x1ec027821d0c4d04f6056812900ea4ea42b89023163a4a4c87e93548253013c6c1807a815b10ac03dc7d700eb01ec03a813d015a00042b8816f02520fa401e40f385c63df203ac07500f705bc42040758af21c4c34a84cd027a013c03d856b015a00042b8816f07d230c404984d301e609340a8803d1fbe453c257910b00ea349c11c40f3914203cc3dc416f885601ea09ec04f1b0601ea094c13d271a15042bc935502521c2a09ec5410af206042b8890f067e4d541268db881e7304c51440938e261a5463a8bc71826238203dc07b191e01ec07b809300f630c411a84f280f702b404980010ae22bb42b987130d2a03cc03d891302de04f415c81bb1bc206bc63c8c83180e0b8c1c6824718dd06ee1238ccc835f13441a08bf512323cf466b413d95da15cc389869502de244c388865b027a31e45e58c1311c904f609e8cdd188e45fc66b407b81e6024c000804f0ae206bc03d8aa7186a0ae45d48aed0ae61c4432d910d11a61f1443441af81e60004027857100f62a9c0798093015a10842a49331146e2bb42b987110cca06bc66682231bc106be04980ad059607ba079caed0ae61c5434387130d2a1c443328093000206ec0d78347186203ca0d7c2ed035d06ee000804f0ae206ec03dc24d00f503ce187822901e50c3e5e388e118ea2fac5b942ed9bd2013a0f5c41d172106ee05682b9012606bc0008aed0a92108499881eb09e62bb42b987110cca196c176841703760c3c54c8aa109d2478c363827916b90c3e64387c285db2bb417680431106222c27491e30d8e09e445342ed915e22ea0f5c0ad05960ae42b987090d6e4644388865b000207bc61881bb03d6506c7248b7083d707ac60140f389a22ed407941ef884210620ddc80f12c106be0498aed015a06bc0f781ba848f0fa45aa41bb8ae61c2435b87110cca0d1c0dd841d1b9107be2108dc915da15cc38486b70e2219940dd84f304460bb20ddc9ed037607bc0f541bb9462134426c8a1b284a288a0d7c00101262bb42b987110cca1c2c0dd87150d0e1c4c34a8541048e06bc1878347a60613ca187ca290ade373c0f78a0913022382123c0ad09c211ec0498aed0ae61c4433287090d6e108494984f3048e2e44176c8b503d6231a123c4211722088e45a824683df134c4ff91e3140d07ae6408c6b284a317a0ddcaed114213cc4578bee825304a444a40938376024c42041bb89ba00042b88093049a07aa0b7cc63196e2f7c6128c2911f9024e1b4816f0ae2000412691ab01261ffc54a8ae9129e47a45624093815a15c4000824d09ba163c0968161012606ec9fe84e722b906ee69381cf1be9024e4a0885312721f1c049893682df06ec017800115da07bc2b8824d01ee05bc3ef805d082e34fc6f041ef81ee13643ef41bb89ba00042b881bb03de10a40f541ef805e114c1b484dd23564fc48d684cb1a4e11720f5c3e91e4506ee00092de82a315ac1348f2117cd051e2a081470e1615cc2888ce4828f1ab474240ad8ae202b40a381ab11d5051e0a881470d0207ba0a3c151187e02b42b8814724ee06ae2138596828f013c0a381511bd206ac1dd81bb03de162c2c38b8683770eec0f541ab82a2088c0a885790e121adc0f583750086134454192031541054605680010ae20da43db842702a105860b88368815b15c4056902315da000405685750e261a54475816105da06ac0dd830f09a23134190cc1311a90c3e64e8c1311e10bb60b08aed000202b42ba870923221c4432d814706d205c415c82ed15520c3c2dc8ca718ae305c8bf8ca0861f2dec5b48b7f22fe2d7a176ca6f179e2f345e8917f175d05865768001015a15d438986950e161ab433488eb028e05840d581bb00861344114ca9d182621fa0f5c04309a22a620b0c00106d205c415c838f1c4e147c52e8a73158a4e3c13c81930d4902b640e80ac81e72f6c2688bbe815b02b40a38aed01e609a40b08001045206ec2b98709232207ac7248c3482c303cc0b0852883d7010c2688a5882c3051c079826915da15cc3858001015a15040b081eb116223a4459929f16d23e0c45541eb8572051c079826915da15cc38586ad000202b40d581bb03d64a7ca0841eb970213445c5416195da058445888e911de104c459841509d24adc4544161857215cc38586ad071e0dcc79740f3828e4144272817b01e611ec2928571000209341f38b9911ee1f32079c0ad009e051c828819f1dc22bfa056c14709ca00042b8836905ea09341f38aeb2292245477282ed0f9a02b41808fa522a502b657685730e161ab434b866906d202b415c814709ca41440bd8171000207ac0098031061e058444d80f282c324fc0b0888081e70e3c1c98e2706e6147c5398a5d01e63b22187d3fd0a06078a079c3150326073c9b6938f04ba143c63188fd01e60d741a342ed828e139400085490ae20da4229817102a20ae46858c1b0806352c0c987b70af21c2c33486ad05da29c44408ab71556296c070825a85db0e4c7fe8dd6837730c45374147828e15c40dd88eb07ca408c949883504ef02bc2c392ad1ae506ee2b88aeb028e15c40dd88e911de165c2bc84270e1222cc129d191283506ee0a3929309e64d540dd85790b0e109c38589191956094c42642298a8215e444f81ba83df27a46f041bba6ba4d520d5d0f106bd054626e824d20460fac79141478002)) (q (ReplayFast.packedGroup 6 0x14ec009829483570004049888909b205c433e8a630fee10ac0878e2b15c505c600089b50127024c111859f06e64c0c54e84f3154e15ac24580430b0e16d2049c59f044604f4267809303560d8426b8599027a088c2cf817110fe27745f68115111a27fa1b0c2230b3e0d8452c9303153a162c2dad0dd15310d862cf8223027a133c1b0809398be31d46ed83c101250d861b0822306e6360c553459f8446176c0d58223027a167c34084f310fe29bc95087130c0e153c3ae8043092a341404e82b916aa0ed454187ed021e036c024893c8b3f06ac111813d10fe0d840b88a6f13564a8438a86870fda043c8f8893c8357088c0d5859f10fe2a5c0218a9d0b0e133c2e5459f8b3e06ac1b98d830521167e0d588eb04460dcc09e84f309ae167c95087150d0e21fc5378a9d17d629620d5c5710d4a16d40d588b28b6b16d41118a970086161c26786488d4b16d444d84f30d03133c02145b5913616d233ec219114916d611185b50bb519263248a988c5701c460345db88562a9a2dac22306e613cc26b83610b3f086445289aa86c3088c09e887f14de29643f6810f1c550cde02e8d9884470dcc11185b50b3e4c0c20484d5084e2d2431a8b390bb615d4273844b066e0d822dac22309aa16d402185871bc217bc4f445b58446167e6c1837284470dcc11182190b6a167c44d45db96722d24682459f882e1354448875d25421c2c36e856f202a119427584470ada2fda2b7c2bf10f90ec622c9446844715bc11185db0ade088c26a813d000215c428882bf0761088e26a859f0c56162c27982228c57105c7cb88908b3f21e4a068a6a8adf04f426a887b14aa105c2c58de10aa629ca1b9c56f06e618ac2cf813d0122226c981875d148215542ba87090e2a1a1c33e8427154d19f6412827b14b24dac0b889aa86e7167c2b7813d012219f452085550aea1c2c3408373207a140c606437393561a441b946818cd204f429484270ac119f62cf8aa70c56167c325d2a10c5b1c248c88da7148118ae2cf813d14dd167e2da859f0bb70d1c981459f8b6a105c2b7859f027a024444d887711224a8413d87090e2a2094343887926d605c443545b589aa144415f84f30002225a2cfc13d0b3e105c43d459f8b3e15542b7813d0b6a02422e4c4db024e50ac7b445b589aa04f40c085111bc2053c162858b134e29c40b88a548b3f04f451e459783264e3a2b7c93d000215bc20b88528adf135428882bf09e6225a2b0ca6f14822a7443f85550aea1c4c34a8c1307822a62288c5411396144c2888d508a6f2a9c2138a9a8a671624113452994de290443f8a591d9a2a6a0b6c16d0c2513d61eb84f48a4b25044d7907d157d147e6188a9e8a17162c78944f589aa0fcc15f8778809f0b0402743c59a120f141ee87f089d72a8420b888a89bb21c4209841510dd12de1d1869b0b3e0e8222dc58d176500a622d8028895f09c47934495883a27aa22ec289109111461e68e52883303ac6eb43f583b6135c6e2439385fa38fa1c6c6350a0617221bcc57120210dce0a78180869f099c4608ae48693092414d4347884e1d72114c57104510d06226833f86f63e2a114c26718f608a209ec5710002404409e42ed876a401a0b8cdbb02e23a84009895118120a5619485f482a7152c0a94223a38237820d7d32f109505be7269297169904f66af813c82a7163c26f8494827b00040a9813d145e253c5538f0702de2b6c2078181826a328c6f0416f827a054c0c081af0ffe05bc3288711152a0f748e2416f84de10844a78f070a963a940b741af8002054c09e894f1e0e04d455389bd145e1504448841723724f6c54a4181929e2adc4de8aa7058a3634371868b10122b1209ec1af02a604f411184d725421c2c2c2854103020a54212826f06810a56950870b0b0a0a52111c153035e04f42a592a10e161b7421082ed04de088c19f893c844709bc210854b25421c2c36e8347044624ea1a3c26f084204f41a0c54b25421c2c36e833f97e205ba176c153035e04f495087130c0e1c2c36e858500da0bb449e887f029e363489682b90eba2d544a883b5013a2a0c3f6804901b603e472c42eda5421c2c36e85851b0e214c9ed887c827b4a8438685850a8226ac26a813d1ab626ca09ec9ab0a964a8438586dd084204f413789a904474fd40b741af82a600040d7822304734a843858b1d0b0a44b2111c1af04724a8438584d7029e088a0a9c00115c600044da82ed02a62a7c27984090a162b22187c5ed17350bb64da854f0b0a054c9808de0852f10946854295a60644b2148cab7154e1bdc56d4239a5421c2c36e86ad047209bc2118291127e24f42e188091d16010c7028d0a852325fc4c5841315e908e642e8af4846b14245d942238dba088c236413d8d2204f2114c249052d088e111939f152d088e9ed8d20835f1a440d741bb858a11b20d8c3d11b5506be85584f283030a444a2416f9a16010a0a9c4d9153d05461eb8dce827b13cc4358417135504a61378294815b3ae464c407b8fc2256c40c407584de2c2a027c3d10f19008e13888b8803f104c1e882bd028d000624f8129009e01ec0568075000215c400f858d149e408c2c68a4f20a206cc112846302f60fac1268ee51732054485f90eb004606c4710910b02a640bc25b401f89c201d409e816f003e11ea0b7c13d0ae2000412682cd0596) (q (ReplayFast.packedGroup 6 0x17e13888db09c6152c1da93d91d6214d415c940114661c7c0d7404b821a118c51580290096017c23180430b0e029c20784091ce6201c24a84271e11029e28882ed26a9017e98b89aa809704342318a2b005215c402582b908da194438883c50af1012e75883b51ad500a60868297044a109423180eb0ae202a4053817704e209ac13780ff14560574126829f00523acc81c9065009610c41408fe8809715c49af8d6a805315c412681ad08c640ac4a580291ce604646e88f471d3e40b483a807700bd00a614b846302ba06b40148571049a28ac11d853d0742006c11b83b50a7614f40258443056d0a7e0bb810d03d64cdc1cf826f08c609c451580ff0ae20934231815d0116252c85f8f532176060419e80f682ef05dc1cc854b021a15c4231829f049a083c054839f0572109438382d3054a35644648511088a3e7a14fc0a70a960a7a0bbc10d052e10942318571072e0e8429a8177027a293c0ae4177884a0e841c080a9049a0ecc0bb9422856f0adc48183150af21c2c378804314ae3cfc4d443978a96029c1cb84630ae20a7c12683970a96083c7e08d2f28010a7e09e864909824ba214bc129012107d6407893a821b04342a5814384d60a5a086c10d0b1e293c2b686f8821b116427b861f024e136c2c7854b08c615c4a15829f021a07d41cf849d0032050c2e58564893b136c27b8127285604342c7849d1f8107d626d84f7024e50ac08684630c3e10941d391ad0c3e13dc2c781272856136c0868425074e1bfc2b881f5093b17e4096410d8a5e043214fc425262a472424e852f0d360e8437f829e826f21a4381813709f213dc35541378e0604dc439841f02ba17e47fa487586e231b2439c869208e0572438c54f1bc121a69d493be90c709ac4604733914a14ec2fa45978a3a165c6bd46bb8e6a16e21dbc3b7081a0dd45c786bb0e5a1ccc3568695272a357242fc1851dbd17fe0cf84568b4f1bfc67344e588b2131c0e6815c86670d44198813285434e1c8db41898666062415081831d860eac73f42a19d6e0eac73e4189896206240c382a0818b17fc2d384e5018a033c73d44e58b4e38dc735433389ca0eac7f38fa91d010326064833290bb08145ce4855821e239a426cf7d219206fc89444e59d8642c20cace4309ca0c040ca484b9ede397c17e8f6c902f4d7c1f4881715fa0bcc8a44817a6be0fa484488171212244479b845c908f26744cf844d108d1f3e171805d1ef903ce4ba899d132224c43e780f2839708140e5484986ca22fa272cf1b206a3c6c69d8f9888af139422b815708f50aa626c84151eae0af41544847932226144cb833f133d0376270942901ba05ea422c567214520fe0a48368906b11347c545598ab24b54a0b91e29063154c55e482b86fe16442a59295267d209653c81190fed207e0bd9387206120662a28aae902b150c60f480f829e26a2406c27127bd2026581851b1019201e4a1814f13611f862c28d888fbf2bf456b46278436189a3e6c83f193e044447947c59baa0cba3e1c3df24011ef61608a968f73150c2098f508f6f0afc548818a8f670dd41dc92ec8d8f16141f7451988ca146436386e28f1b0d945b04779879638d2382cca519bd1be6187861e8763163c1d846c78d1635f216dc1a105b5042e2c78fe480cb019408546a585820afc5de4649898226fa1c9c3931c8d130600c91fc864b15c4192882a870b38041c293a10152087c26046138dba181e7528042825315c42da8211025205c22e5c429065116d6231859f82ba04f22b7c4d71ec9158643c841514b514de0c98d6282e3118c0b8452985823e1a275cb95102a1b6a1b9c3c1105906c61b885a082e30dcc0b881b10ac10dce0b881b114de02445208555012615d4385866906e6049c0c9918714b233b40ae4373948215542ba870b0dba024c0a48aa109d6112434884690e1619a43848a4115060b0454b8c9b08424cc452c852907da209429b41b182e206c49818093029204d452085550aea1c2c8968d5f135506c62b781710126167c38583731506226c0d88a968b3f15c49509011154d15be0b88a410aaa024c0a48571099e1a44021856f1542049c6769011032629645538fd70ae915be94e8449099e010c3488153152e1c2c36e939f08d113ae0498149258613ac0c044fd874e00cc37c80aa86e705740a9826d0bee138c09685351c5e1ae40fc417182e2105c26a81ab812605240c0417182e2224443b855509aa024c0a4813503560d1e9818de08357024c0a48347030105c6049814909aa4a8438586dd0ade11b2049c00101262a7c089c171000204f4049811317822b4c259888c82e300040498abc8227024c00093010002024c08984f3157a154c6f0858915c6109c56441138002024c089813d14f2024c000888902e213f2089c0930002147c08981ab06e5088e1e0919282270dcc0898001012623b44448171044513f655e8ddb15a5088e924857282e31c4c34a8abd15a604be1e08c12822713641b984d10b3e05c409e8001012602442da8ae309fa044c2138222822723b42ba87150d0e1c2432f870b0cd2292c5318275230e4b34147828d025e044c309816b15b916d609e8171012216d413482948b6b000404988071dd9167e000809311110dce09e8001012629e21b0cad3155e292c259855525e10a5681e822300063f1a111c8a51b76) (ReplayFast.packedGroup 6 0x3d6c82081d101da034400e90e2800b005c7d88e0901ea001401681be804b438400990eb00c2439c02c80171f6207fc0208f5b004e01e40128ebf005700ec0344025804a438c00990eb00563afa034cd750101010601290e321c207fc00990eb1bda37bc95d90e5008201a4874801d08ba067a034c06121ce01647048087086a079c075819e804b43840ff801321d6018487380591d7e00ec184807f1aea0092015c30306d5004e009802b1f422b02026c6cd13921952015ce09002e3ec475f802100fe01342e9825124820184873801321ca0d5c02080591fe6023405c86892082438413e85b2800b005c7d880f50009004e7d0802b05ea128c0094067880210ba009c2ef055e004c00b8fa125760f8431080691eb6049400240619d7e019c874806120de005c7d880a12081018603b90e305f2018203bc0171f6201dc7ad8067000a03d483740679f42005c7d8807d21c64104875806700260ca475f83ed06122004837406780ce3d6c03480eb20de43ac041904080fb019c7ad80779bda00747ca93490d1a067a033d04120de005c7d880f5010643aa030c5ed21c9001603390eb21d2005c7d88027000a439c19a835100c20c2c75f40058bda019c87590e921ca41bc7048435000a0e743534067a1d2005c7d880271c123afc21990e300ce34f403b85d3066a094487391ad20820fb468f906e80cf43a47048ebf0866438c03e8ac10bda0a94873806719f20cd42f4863906da10c46b291aa8107005c7d8808f1fe63afc03f86e101a2183c87180e500c70fb48d6402d810a19d2015d2bb21c610c48748e0906663afa00bc08321ca37b46f7802b002e025c04c82f08057018c871802d21d600ac1848ebe8057410475f906f00c6438c01690eb00560a8c2188e09004a1764312811f09563d6a012c0250101020e01586031eb600b487582a3086238247f983ab20de41046ff811e80c74aec872802d21d63afc181802d1d7e00ac0cf8f5b257643948758e091a7a174c9208ff320820eac05d402d80c600b438c90e2805b0a8c016844321d100b60318ebf005a0d4416340639d7e439403190e915820d4c01690e3073e00b4871808300560a8c2188e09033e3b3c7ad82a71a7a439c2ee83350631018e22182a2805b00ac15184311c120d0c70785f3026500ae6f78ded054600ac7ad802d1f9500ae820906f1d7e00ac8718035054610c4704811f0c4649ec69e871d21d60c0c87291ab093e278a015c2a3005603ac2188e091d7e10cc874906f00c614340db90d880ef34f403b8362873b189408f904086870d0c3018f5a85470e74151883921d50e7615183e28663129c28687c085470e7487292bb1d7e0dc487482a321d60e7487290e306623824199ce0f0bba18e419982c6873b0a8c875837121d20bfc54383ab1fe50cc621a906e858f17b487342a3873e438c1b890e9071638241ce90e50bda3afc8738307004a383c19882a3058d0e761cf90e3073a0dc487482f90a090b1e16385d48a0b38246f7881b07d20d0c7ad802d0c062c4403541bf8a0a43620dbc1b3036e06fc868813721410dae95d90e480c301f41b580608f8311dc6fa42e586120c0c87182e521c91c7e24890ec8713484c0f083888e074b6c83e46eb8afe44a202fc05f10251aae1dc8e348d1b09c468545af9a163f4c2d7466384f22172324cb21094d17e64f692a6830f440c89781871e01157e43e855f150915960c48d0c893b0f1c90144958cfa298a22ec2d906e10f1605b82f5076715fc80d43a78a8620620b9c01102e50e661cc83a71d4e0bfc75443a786020c0c84d4399a1263a8c1859094872f0fb42174121929a04844dd41a183424ea20b0d2fd02c108b62ad822d0cc61a8a104d37d0b7106960a4813c82bf09fc104413989b6099c0d28211020a04e40af42ed8432098a169c54315190ade6678b5706160bfc75b421f878e4f8a077c4a501de000454940ef82ee12940a2849f056e2a4c54a893b151e153c95087110cca0b4c0ac815702f6379c10c821f01de28fc19388b700850b4e541887d082e0f3c2438de0856f05dc252814515262a5443e8a83082e13cc2438d5f02ee2a542528a9314ae4a8438491911c9229b214fc57525420a7a077cb0d01de12946af90ce853f154462141f1849a240a077c2b7053e129412481b305a60adc23b8177094a051424f8b4b1c62024437a81e9041607c4411868d0c6e365462c884b030e3a7c0778e908417140c0e693fc83e344cc87091351db6445401281f105fa061c10542d3856e0a7c15b847702ee127c5a584a51abe09141698903163231244ba8bb917463102169c20f02ee12940a286f509c21524286850106e20cb437593fd239646ba15bc4e11fbe46b41b441e984d2138477c81a50a0607a211dc82114d905de0bb8c0b09f2138411d82810a1e0734909842d06510a7e9098328850310ac1b8423b82ee114c270847b085a46b20d7cd0d126239920bbc42d065904366208c4909d2311207fc49f1695029e8158a7880bf1f0422e811117d100a608682970ada00a2018c03700624b3a025c425020d00a623180a70052169c09e4029809615c412689c7021a00a4025805f014e0ae40bb859101fd05de2bc870b0dba36cc3898695146a144426a8bc718ea398c41940ff8a96012c2718c92814f012c13884e3005210942a58ce1074d)))) (q (q (ReplayFast.packedGroup 6 0x133c2c380771e921fc2086c7fd0086112c950870b0dba1fac6d887ec82131f643fe854f09ae16149508de102121c2c3fc87ed1b0e104c3da80290fdd04263ec84d70fda1ff49e287ea80f31fa403c8eec820731ec09440dd9196010a034c5e5008500b60348427005a03742528a92805b0374252849f15ce042424f806905ea129406e854909c2306c081802d04da09344278ede805b00b406e84a502063224086849f15ce045c17a806d147201744278e60820700b4021849f01ba12945738103089a13a424186650e624b5208bc91711a2246c2ac88fa821b045c072c4a50289037603484270fae152427080691836106c086811f093e03941369331084e2bb409584d10aea29bc38586ad01ba3e5c553412b95da161c09992a109e604ac384413391663c141af40e5805a01a4213849f023e04342c3854115da15d43858709232204cc30684d309a228dc072915c826722cca0d88ee8257094c477411f80d20dfc016811f06b607e208fc4770001045e2138068821b00b402140dd94ae296c52c8f5714b902ce27488b7282e48ba043c55f1b3e0b8c3f84069805a13842a4810d0166129424f82f5085613fc6af8087087e110c998850f0402047c573806902ee045a043c4a508560514016832d001602cc6af849f09fe0bd408684e10a92021c2878441235e4cc406e80010122457423b8d1b1bee3e9c1d08f0481bb241c5738ef50256045c7a280dd0e0a0b8c67e813281bb425c1459162810f129421581450166357c24f802d09fe0bd4086832d0a1a047c5738445108e04ac08b842101ba32540c482e3212e45d487d917720ba407442a8355010e05a40b583fe83132b9c6228c05106a30b2059c4a5016604345678aa5005a127c5738ac306f620d4021417785c609348a5412b97e62f945ee8341179102ce24f80b3080600b4086915d085633345768a371bc102ce016832d0ae210ac0a2800100162c4c059809104e60fe497b40b38856127c01692d7016613fc0c4410d894a00b4086811f0856127c955411f805a0cb4005802d000215c408f821102ae024424f812a823f084c24f80b38002484c179842b0a921384712802d065a143423b811f0806108421f80b3060a27b406284f31051047e00084770a1a15242708e250e5600b4392811e821b139c0868177031313840008477005a143c220832d00163f5424f84a50c9201b4221829b1a3609241448fa7074202cc57580c51cca08ac3e38eff03ae0cec3dd4177893e1294573802d0856010c2748aee821b10ac27384e1094a127c016818901220914287810d01222b9c221817f05ea05dc1988e188313139c27084a50a1e1104221849f005a15242158145032a4cc42d78189219e346c0bd85ff03c5062617a92af03aa0004573810d02ee0624686419589ce1384252850f0856051403684410886127c01685490b5e0bd413992f701de0fe400081af15ce04340bb81898312045e08b8cbc82ef267c4d08559132104ce5d3855916c904960cb8662823f3dc448189ed118e13cc603411b8aae381a08bc44d0206318465f8cb109a213a46d741038aae157465f4069950e01a462440f588aa11ea077c17f019b349c97b40a389f205dc44e4041882e13642e2402d805a010428080ef1139018606287ea808303d4270850f09ce31b4252849f15260a7c38491911c9a2a52016c4a502063f8c08184a5093e0bd42a48d0b088600b4020826d0235010624f82f5094a10a408d84e10a9236fc9ac402d894a03d4081844318da0514270849f08a60bd4000847b15ce0184020802f053610a42768d271bea00b2020c061094a03d424f800115ce114c270847b0206110c2a48d0b05ea06cc1368ef519b2045c1cf80411eba446489a90b91dbe03340514117894a0f9a030c4a501ea127c0008ae708a6138423d8103088631b40a282f50b1e15241f38e55072a06f43908fd5005e06544338061022d046e23b81f082130b8c5614103820611142148501113a4ff42a48d0b08a613847d2832908f6075493f41038836040c084889d235a129424f82f5049a3862084c4210836108c2d684a501ea127c17a84e112d611dc276819f000207b46938aeb035d040e2d6829901eb03d49ff821108522c3207ad3ff0bda114c270858f01ea129424f85031d2e4ff468a8109000211ec57382a705a2108409681cf12ee0e7c1268103024a0014016806110be3d0a084c50327fa082c97540f5a7fe1384252845301ea106c4bb81df1ffe0f9a07ac45309c20ca48d6927f041611ea015c5010055039650484e9140d0346014809281772b9c4c882e312e902e6071893481433c24571409992961fda04bc4591565023e0848d7719d102369a282ce810b046c9b8843c8107114c2fa815702b20884193801a81033414021407f8af2399c389407d82d6001203cc27b04f21f9433e87e680ef1fb44f8840f084e1fd2034cbb90bfa2d92030c8fb05c62342020c04105c6209c0878bb88083210c0878bdc805b26444ba896512621f5443382e31e9500ae96c8ee6804f107c4494025840a09ec7034021861246ac85740179282053c4d740138846024a002d06f00c2439c002835721ca0d6438f4005804a43b400990eb000a0b9475f4005804a43b4870801321d601848738059002e3ec475f802100fe020401585d903e607dc31290d9000a) (ReplayFast.packedGroup 6 0x836209860c84171c0c9b5412589a604920fcc405270107de267887083e724fc04f885283e30afc3de408b8116045a003c293000d00d601a8afd01564c44237940683db00b44a341e7856209ac1c241e3891e4ea20ebc3d11545073e49c894904820b8c1e289348363163c52740258ab600920d7c2bd0f1901961388064831b136431941878aa61c5a0b3c3d9286504c62a18f50812b09e42cb408999a62d1203cc1370226051c159800d828e044c03c814715b206bc56a85510fea2514089813715160f7402485730e22190432d800d09ce168431a835d15b60c4c18884e905721204021883f0319003609b81130fea051c56c81af15aa154454583dd0ae61c2c3788089001a06c2044c58f0b22010c56381cf153900360a38ad9000204dc089826d05ce100c0a387f5128a2b640d78a8b07ba01242808ad50aa215cc38886410e161bc43568211051206cc3b78771029211dc0988191031a05a40b381d7155a0fac0c38ef701120b0c15d820d19ee196404a800c83af06bc56a814715b204dc08985f7158e2a740e780431b06457456d41cf889a359a0d7c49f028e044c03cc07915a5065e82c91850209063e1cd82ce828f128c0cb8ad48227050456a8147026e050456a818f022617bc56d8a9d19da29842c581270326138c2a184d5035e292431486710b364c0c51a827127be00a456c41af953a13540a08ad50bde2b6c0d78a3509463c2a0d7c14115aa15b454e84d50a8604dc0c781130a9617bc56d8ced14c2162c09381930c3e11642718a77083a0dfc5fb83270762085434d938f076a19ac338870d0b361c8c981880d15b1044e54e814115aa2c74556849f15a6135416284a302262b620c7c0431516063c56c8a9d09a206bc00f8aac835f050456a8147031e2b64021814115aa00a40d7418f8282128c56a414188fa29dc0a08adb032e2b6498e87092322063c6d38a48831f075c0e7818f0085073e23e819702822b6498e87092322073c56d41d7826e11f40cb814115b24c7438491910e161bc456d8a7703ae010c0e7c1cf2409075e22684e90976388c0c982ed14c1073e09b867d19b505060a08197953a1294545894515a62aec2248db10dc619e415f82e31a92045a0a0cad90a8215440cb8b1d0aea1c2c54e81411b06010c2c384d10c1906de10a853e82832b6423e8091028206da0dcc4d11aa9065e56c8551026e236c0cb8ad308922a7404981492005065e09b88db110e2b642a0929d0e162a747c180a30085059665a8eb2826f026c56c84a515a604dc56a89b3128a41f437286431ce62a2c0b28a77040a06e20b2c13701362b64252894515162b4c56a89b302ca065c83b4165839e080409b809b15b212940ae894515aa05940b58a49048237d20e7c09b15b21294569813715aa26cc4a2907d0dca190c7398a8b037306440cbc0490fe9051e24f8ad2826f026c2518ad8820741f45ad88b6813726cc0818ad5026e065c56984d70136010c2c381468137026c09b819715a6360c0b841978136028c0cb41b794922514122807c832f26cc02184d30b0e04dc0818ad5028f15441a341379366051c0818ad5036e026c09b81b90806026c2c6810315aa15444d98043275211342ba8a610e16065c37884bb09ce2c8431a80908373040c56a8551037208c404d8137981604dc00041b995a639cc0c0409b95b616140818ad50aa226cc0dc809b15a6135c1a341b9936615c40a3810315aa05140dbc1b915a5051e26c8a9c820715044d9849f15a6135c0818a4902e204a42aa8a77028e2b6c13d8029163a17420a3c49f15a6040c2e48296820717bc24f8e73128a26cc56984d70ae22b6c2a792a125921c2c021864f024e040c0c993b714ed044e811814681372a744d98adb0a9e16142b88541028a221c854804080f32a7456c81cf008601e431a84fb09ce2b540db82b9058a2ab40e88113029212e418e809b158d0746697845a80f32a740e780430896135456c807915b5073e26a846315b2163c6c184db02062b6c56a940d036e221c1628bb3155906fe58e84f2837339cc961410395b2195c56d92a10e162b4c0dc859f09b62b640818a610b1e2a2c0df8ac70bee2a7455690230b8506fe35685411e6214a44438cf1155906de0db81b989aa2a720dbd01515b106be54e93030372044a0d2c5491c59067e6bc88ca832b020c0b041898292024a099c57f1da104ae50e88fa80d32b3c56180691549047e22586fa81830304988404b84de012a08bc7ed022e1fdc06f80770ffa04ac3fa84a30ff204cc3f541178fda00b424f87f50ff2103c25287fd0fd615441c8836523b1043620991a1021348ac0c540df8fda04243fa802d0fee01dc06f87fc82131ffc9ab87eb02121fdc08684a50ff904363f5854f0fa6373a084c7ed081e118c2c2811f0fee01dc25187fc81bf128c3fc87f702561ffc3f885850fda13542a187eb057e04243f7842107be39a406f89f082131fb415f812b0ffe161426a83750772104c58140778ae201dc08681170ffd01e60d2912680ef15c403c81090ffe1f6426b846300ee02640c04079831201e43ff84270fea1fb403b87f1181e13549a187e683131fcc2c480790ffe1fb44f884d50bde3a246f040799abe01e20bbc41312dd04ae0958e33008504ce3db87f082571fb43f582bf084e1fcc9cb8b40823f089c3fc41178086)) (q (ReplayFast.packedGroup 6 0xb140a486690d0e06fc50b8b3304e2137c6ab8b85004e3de464b40858cd209d49668317230e02140b6828c838b0f0439187130d2a054438486b726821ca40ff83af0592509416e8322835707440d581c5112207440e781ab03a607ac0f98c83081e07ec3858b1b0d962e920fdcddb197507ce01481ce83d7074c0e781d1035600a466a41d383a2073c0d584d7036615040e98aa7253a1c2c3868b1b14d64ea40f38f7915a1074e0e881ab177507460e8813d0366118c0ae41d183a2153c2c284d7202507462a785750e12464426b85851bc2074403c840f1c9229620e8c54f0b0a135c1a381b309ae073c03c81d12752079c5ff41d184e613ca0e7c1ab04720a420d5c07909ae21042bc870b0e2a1b7433486f10d0e06ac0e98b1d081e073c01486cb14b22a845ca8f8f1482045c2b592c70c6a122c27381d0839f073c78b41d389ae21042bc81ab0e162c6c9aa8587008606040a78863126d06ae26b9303035507460218b430c0d073e094863509ce07146c180430b0e073c2bc870b0de2493446581931b8e44b443c81d11639073e6c180f6838b07140a480eb0125071626b8181082201e20b3c1672772062a0d1c2eb0e7906864718bc9022a31da0cbc1490df505e61228ae71ee2261403e8b248033006426f845f03460ca42654175868a045a0a6c00d022e3144088887a81c725944338115133503560bd8d1b1add033e16d93a8818311242b7408f813237140ed814f03e5001e25184a5011e001c8388cf502c5001e90080cf000e05fc047883901820abc06a8179022d023e251808f04de10942a38d0b032e023c0718ddf1d6202a43a1920102fe37ac0d08197011e038c6ef8eb101521d0c900817f1bd614d45d98381019e03040d681d305e61592071c08f019e038c2508473235605d45d940e3a402038c37f814c81c7128c0cb808f019e03048d58175046a159206ac0e31ce602641e180d4832f023c2128197038a11dc1d041c5832e023c29a84751765065e047815d0b4e377c29a8a4e820739cc04c81112085023e04785ad02060a620bcc1971fdd040e003808f083a38a4217408f8206151c04785351f9e023c1c09201038a485c0bc81cf02e60ea20e2c08f07020e0c29a81eb05ca07120f5c0cf05de159406041cf819e480406082ef0aca05fc25086ff02f107160ae85fb08ee0ea2047c103019e480406083a10d360e8c055808f03d635a40f081c5096e4aec2498564838b151c1498d0a811f0e8c1d080070a8e46d4217858d0069001e0e28103011e108406792010182151c152930d1abe128c016800702ba05fc2b241c5811e10840e280a926f2357c03541c584de023c2108106811f045c0e2842304de151c6e6808f1c490716057816282eb179c1be83ab0bad0536251817c81ab02dc3188e8c8183033c08b81c502c6053410f82f101822bf40679201013a0b1c08b8935016e03540a9827d065e08f206ac0b7128601e408891df02ea03520a6c14d02c7031408b414d923a0a249008103019e045c10f82c7018205cc57e86a905ce0b0c05b8fef1276073c746847d128e045c49d8045240205343a8816302f23fda0b1c1031276033c17783b305be058c0fd901685cf128449d82f316a20b9c4aa891f0f9e255a173c0b705ce24b479642f181822bf410f8547083a0dfc4b993ee858f0304429421f822e03040f980af019e480410f8935016e3e2210fc117019e0ef449f40c1822e033c06081c5878e24ea060c4a5127a0b1c167821f1b22151c212804b020648042be81c501810b1e10f8d9104de151c80c8971084a377c5aa8d0b0a5e14f43e287071ee50b0e9008934843f48040678117016e24d20cbc0b701723842067c9410946045c5438abf240201240cb8a4502d648040bf8ec7019e3a6a0cbca87157e065c0819201043e0b0c57e82f302e605f4163816b14890b1e5438547058e17042be80348587012473b83d9166a05ac161421f957e4804522816b150e012410f82c382fe39b210fca870092480455f8a4502d6065c10f89af20ee00b455e421f815e10846e682e4832f065c2518abe802f005c55e41c584de151c6858b112751065e9008a4502d6045c23e826f0a8e12945438abd009241dc4d784e3032e3b1c2e09357280201e2081c2c3094a087c55e84491282480452291b3158a16042968f4f1c6205744d780170a4a040c26b86db0dca010c323865309b6364c27384c7032646140e282011be9087e1618f4f2402087c49a893b05ce045a10fc4a505863d3c90081171c6205740bf807d147e038c10f42e7816e0b8c1e382f520350b961368f8c85a345cc8bc848122050b1e61e8e1306120c0c87a42c39e9e2a3c7a782c3240229344a491e7022d0b0e7a78abe857705fc00242b38786045a04fc09f022d0abe90084a30422065c68642a58fbe0bba151c02d094d09f665c804284b3150c4a340f7908209f4a01802d04b2161c07b82a284b3096426883c918b90a8e4188de084fb010c2678587103a03dc6f081810aa615440a480d1157d03de40e827d05460ed407b8b55057209f421382a5055e2de468242afa4422a1a152c3c900ed03de152840901ed0a9655c83c9022d0a8e016900c84fb01e4139c3db081e0dca129cec51dc5094675588ad1fc108c62bf8df484570efc3634227840a012408c81910c7e47c2110cb1d0c15) (q (ReplayFast.packedGroup 6 0x20e8c05900a6015c0368f628387078c0a240fb8ec21c2c07d8549005a03f20cec44d097d03f6004870b001a0a0c2c586c10e1a150402a805920be1db403a873d1abe1d540208766813f015402c809e81f719a402a80570ebe1efc3b0409f8ed2080c3b640858012019607b8578801302143b180090eaa1d440e8805500a6015c102809f00ca071c2cc80fb0c361a148f8409f83a21dec08a8147013e053c0168772813f08140e8805300ae070c04f80658a561a0c8f840098012019407e81958eda102c39e40fd8012015402c80fd0d9205b61fb876c81fb0194042805500a618743b1873d01f6027e08781168013019439e809f001202f62138078801300243be409f817a0bac30e86d90ed60acc6094009817a00240ce816d0b0a1dec02a805701fa104417586150c3a4644333825b03b207ec04f81f30f15027e004816d01fa065404f41fb8a86313a0f9c4df0b0a1f6c452853b0432171c1d384e70b3648bc26a878083b3151c3c293311812171c2fa84e707fa48bc97d877e81fb03f4032816d0e8e06543a6800900b233b43ba8adf0e8903f603280fc833b019413480bd013e03f639f819d0e9219c435d409f80aa015c17586150c3a199c36c825b0f0e3e1439d4009810a1d8c0b684df0b0a1dec0328009013e09a40ca81d90f261e9426a874b082e150c02a805900a6182c2cd865d0c3a0d3407e82b9058a02744a88aac83b3106c37e409f8b0a1dec032809f0e7e2984016878b0f06128c3c28d450ee9027e02a805704b619bc30d866b0d321dec0ec84a30eca027c3b3416d808605b404281f300aa015c3b0825b0ec507ce336866f0cee186c57d81d980ca02143b181a30ee6075e016807883a3019439e419d80ca021402a80570e7e096c3a0416d817a09a42c2877b00ca00240b6874f0f2e105c7c6841b083a1e9c3cf82eb0a8a18742cd84d5094a1eaa0b6c77b00b205b497981d082db1dec26884cf094a1e5205ec0850ec501963bd808500b2075c03281d9017a05b43d087570f22136414182b10f3606743c7416d83b201940a3840505060ac42c4805500b21d543b3876909b205b205ec1d904d602f20ecc76303b2019402a80570ec21df412d82790cd219fc146942103e608143ac81190e7107ce3a991fb0e6d07660ec80650ac607cc486848b095907ce0d684c323d90766032856300aa016402b9045091606b2032c1f300ca076402a805300ae35c4799922723da10ba0f9c1d91ae2019497e832c83b300240ec841f1621076600482710a8e015402c805703e607ec2128cf102160764196904483f72c743b4876d00aa01642c482030a861a3c999876683e712943b941d78846075c0048b1083af02143b1875500a600b43b984a30eea11242338750813f062c3ba4085810a1dec00383df0ed2151c04f82830e7a0024712409f813e186435781171b1e1daa04fc41500aa014c04f416da346080a042c08502da1dec3b68055022e1dac3b2837b0be21b0c34e849d03a3128c3ba416d8ef605b40e78547000e15fc26d807500aa014c0368f34839f001c2bf8e3082db05b40a384a5039e016402b89210085073e208840f0e8d06fe268879882db09bc05ec54705062c2a04fc09f01f902160a387a880cb107c2c88b10803705c414b804f0a961094346801b09aa06ac0b8804f00ca27cc15f90150052289a032c01b0356103c03284f5138501960948463067201c44ed8fdd13f5006e0d589ab02e2013c212854b0d1a0a5a00cc38306fe0e0400c80650035013e58e8085155a02f45fe804f18b502f60428aad27862c7414b81ab08c6135493381d713e630cc67688cc810b05b437b816d079a02f423180850c564c2458a408582da0b04228851b079a15e438586dd08d2052405e87150d0e2c745518669099a013c14b8171035627fc1388b1f1aae02147ee81bf03a22daa0dfcc8319da2dda042c17108a20f342bc870b0e2a1a1c38986950e12197c1bb8515052e12a40428a591356009c54d416d952e06fc05e82970356118c03888cd13de05b46768c10837f2c7427a40bd817a04a4537812903a629c20cdc1bf230502f609480bd269a0a5c0b881ab13be2f645df84d5081e073c5eb802716a6162c0cd41cf8b1202f40948bd9177e103c26a934d033720441ed835e817b02f40e7815b82e209ac212854b1a160a5a05ec1cf052e163c0b881ab02b602f438789ce817b056c05e858b03362cd440a88050e160f6c2bc419b8b1602f426a85550fc601e20adc0bd09aa066c2c5815b00f107ae1e480b718f9066e51d8a61017a103c26a812914c215c41258117016e361486e40bd839e07ac0f98a59253a1c2432f870b0892154414b858f095205c407581ab017a1c3c4e240bd8cd2150413a91871b3a4b346ee822f03360dec1f880bc83d707ac0f9cc5b163e2dac13a8dd1105907ae0e7817100522dc45918c730c8a045a0e9c55311fd073e58e829702e206ac0e784d50a220b140f5858903a626b40138aaa83a7135428882c503a507ae58e8df31431074e9ad89b914b5073e14b84a903560c942bc870b0e121c4c38a865f0d2a1a1c0e781d303d6137c03c935b152e290452c80851a5614dc55041eb835626aa0e9c1cf035626ac0e8cc0f052d073e55383250c5a15e20dfc3150e6505b626a829702e206ac2a0929d24ce4b0c38587150e1a) (ReplayFast.packedGroup 6 0x4d5208ec02d026e2c74208888b00aa051207ec8db00a903d66af806080e7162403940f198aa32a48ac8f8311e501f6122807c80c3129407a856b005a127c17a8055204616342a486350a061404216881f1f4e03f423b80f1060a018207ec02d1a1a24ec00080fc81eb00b402a83e481e72c7449d898d13222614a2480bb0619035616580f480ab0354252806f01461384016849f05ea03cc08e882b06e2143c27381f3146a015208ec4e1093e00d407984a5005a000423d83e90a723f041d2824d102d03ce01a84a501aa03cc00e849f05ea396c000802d15262b9c4dd811315860b8c1df884c81fb26444cd80bb28920efc8b940f3894a00b41f440d5806a084a02aca87079e27b47a4805515cd01be051852f1b46300405180351b4615a42b585630a5e16f417a8245012200b4037847720b23f04938837102f101be573806f228a454424082ba80df2b9c6588b3d176e0b8c85c8edf030a0aea02aca87188a113402a403581aa00d4037839502c501be25280d508de045c01a82cb059a16342a4806f073603cc2b5944481e70924417406f805a1294317803581aa127c2528e5b000246ac270845b059a01bc016858d0a920e7c0b9803502f615ac9af80f304922e6206ac0a301aa10741bf840124fe3062078c03303f503560ec802d01e2127c06a80fd094a11c428182990b5a2c9c270845b01e216342a48dd3023903f6270847b0a761294281823f069103c6270845b005a028c8e381d901e2127c2a6856305ea4c8c07e8a93005a07ce1f4896a81e33c3429880f081fb03dc07e41d9805a13841b38ec1094a07cc2df852f08b6078405581d883f7163499f41f386ce00b42708dd3094a16fc29781d987d20e920e8c54121e217120e7c1cb0e16150430684f30b122b420e5c1cb0aea154c9508ac4839710ac420857882670574049404d879604cc46f4009801201320e3c009063d06de0049264825b002494d40d180124872009c0d10026118c038893b029e071c26d858f039e04b2068c1b708c601c40688a950a9e02040498029032103462318071053e1c248c88a9500864b545474013838e152c0db801308c601c454a92a10e16184c26d8d0b039e03440e541b788c601c40a481b703a2184c385829e83a306dc0a4858f09b6071c09681cb08c601c40e7c4210a9615c454a89a904e2054c36b887d14da342411d8b468397135c7cd41c7950a0f5454141b78292118c032861f0982172a032c6130e16019203ec07d15cd06460f88dac804306dc2518807004208040db8a89159626c426b8b950dca190c4a181910092045a010c1c3036e2a2423184a314ea26c40ae88071a2e250c37282050c86064478e80210509070e8f68503000e15fc14d41bf8afe240a0dbc42b151234940e78ab902262b2c3db8a9a834715fc003419d87c6066e0038cfa832b15fc77d416d8afe00120acc241007104ce16085170b2a146207fc3df000d03f609d8e408073189c01c40fb82663b6204fc16b14a101f659d807d1321026e1bb8520810b00b488040838b0a072a02ccaa5111e01744dd4057a5264d5202acc05185a0cfc622402f85c20ba45434009801200bc38585750aa61daa029c58f19e100be042805500b2152c32786170012014c02b82830eaa00bc7e4802d0ee6135c0c481c8805f1d5401780090ae2026c0d581a301061dca042c05500b21b0430b8085005e0a2404f81130346009c3b5819b0ed9027e134808509be163c096408384d62d8a02cc0590ecd01563348085005e015402b876104b636743be8d830ebd016634b864f010a00242a0805900a6015c07d87690826020c04f80010eb613640e3834b0c1a08041ae858518da1eb204fc64f029203f43aa4083810600240008772810703fc3608669010a00bc02b87730ebe027c8c380830ec103fe3608669010a163c017805500ae1dcc04f854908a605640ab867d070e1d8412d877d04ba15ac0db40fd80a6015c7da40fb8d2e03f43b440858086021400480ff15f50216004802f01f602143d792a10e16185c3d5802d0f4e0bac072874e81f7002407d80ff8de61c3403240fb801200bc1448091010a03ec3ba856d0b0e150402a805900ae127c3d687952542134438584bd0cd21b04223851b04b6465c3c587a304322fdc106879c81f7016402b844d239e06fc25e408581f61dd4042870b0de2002401782890122010c60e805900ae067207dc49f0ee500be017800901f64a840b6877c81f7002407f855501f503fe01780fe82db00240178d8309f603dc903877481ff15d400440fb805e1d8c00481290f02127c94e8774805f1d8c385802f01f603fc2fb87730c9e014c02b875509ae42340e440ff8ee61da434b876701fb016402984d512b903ee385816d0e161b0437880fd01f6015402b87a30f561e548cb851b037103ee07d81490c2503f62a5870b0d82015402c858f09b62ecc0ca8c7b1b061dcc07f812d01fa1e2482f8a60832b0024094877282db1b0404f40ff801209b43aa84d70efa065427940fb827a0022017c0fb005e03fc7fd800900021bd42a484e11b7e0fec6b840ff8e161b042a484e11b7e100c02a805902d900be0e880090ae2070c02a805300ae00bc79981d9001215c40e1802f0986127c07f805500a63ce46468f4083b300242b881c3005e35c20e8c0090ae2070c6d181d107f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6605485a90b3a13340098019094a0b940388a8d03ea112c54a89a9147e270484c866a8033004c25480070b52167425282e5151a05740fa8a572752068400c889683432a3400983df059e157c05781911f59006600985a90b3a0b942668013000e006408b8013094a0b4c00383b5026e21f408887e082db004c25288968153004c12085ab0a120a7200cc01311860f7c74c401395260064009802d00333e7c5498019015215041e785f9039502a60548023151902a6549801903961c2c2318541079e23247cf860c803305b454980190a82072c38683cf015217146cb8a8c81533a640098a9280332a4c0b68a8d034a004c0d081cb0e12464438583cf13520fa454384af003202a46ef8079262620541558ef30c550696549816d0026072c3868a8d0a820f3c58e8d970b89004e0098a8c83432a340d580138026045a0b6c16d004626a20b6ca93014605140d980a3005a2a5474c848709e505560b690f882770554021842b0276072c3858b1d08f104ee0aa813b03130544011806082ab15c405184a7093e05520bcc88900fe29e20aac42b00e205e40378b1d03961c2c36e86ad027606241608155071d062621581cb0e261a540bc806f163a00d45568a7109ea0c820aac51b031211a209dc13b03961c4c34a842b00e205e40378035001a22246098a78827700d4037817108560d82037c13b00dd009e01380e68277013c245813b004605520bcc3d112c505864fa860c827705540e5870b08562c742a08de9085a04ec0b0851f0c1905860e5870b0a82055e340860c82ab15042158b1d03961c2c9d4806116ce04764eb81ab13e904362a08ed70c190226049814903961c2c36e86070a3d01be027848b02a1013e291852d0ad6013c0378155021a022407a940502e200d40168a7914962af453183bb200a34aa044c04f005a055426d852d09f2131418a8c390326013c0868035084e382c037856b0a9a148c038881d023a022476b81571b021a4467f8a4082af29e45258d2b14c504760b88889153e2af415489b4821b01bc2b18aa5023a158c2b48ae715862b840868a9282ab158c2b58151023a013c213806f27ba2b0c57080430f662a4a0a8c03501210476016804e80df013c016806e811309ac78f406f8ac62ad4557856b006a024402784270a4605c4211868d00e2284470581f10a21013e2b58089009e01bc2b580350122153429680791872028c0c98a4b14f215cc695871314c61a5499d8c13111103d629888a481132c742b18ab50ac62b0c03c856915ce022455240f1889210ea044c849152501be2b19022806b357c01a40578b12505201ac379005a0de4000806f00ae08a468392131c9600d424f80f502764c8c9498864806b00d41bc406f86f203d41bc800108e20de4000806f08ea116a037c05706f2000411481e100de15242c682a10712362a037c379005a0de40518ae50a9a03dc2b9870b06f201bc58e856b0ad2015c09d808910c903968eb8578813747bc21c40579abe015c2cf4089965e1504021811d09a611344d189a5135e3f444d640578a92000402b847500e9015e04484270ae20f946af8151011203c404d80e50b52000421383fb08e24c3c02b41518136022407880af0ae231ec1248fc28137022407884271abe026a078c4270ddd039621380890ae206946a980e50137028c13b809a81cb02242b88d53034a109c0518057815e35cc58e805681372c740ed88f52559022620e81a50069008e25280e3004637a40728088804700b46af809b01c6072c08987090d6e02ec07b849f008643f40a880fd00462c740788f3b15410546981815081e328d407888db02a34d542688a6f00fe21fa078ca351e762a0c54b86ab1531026e05d80e3094a00b479580f101fa008c5498043154a408c55a8acf09a2026a078c02d1abe127c25280e305ea4c2c7958ae700f2223c549804314fe2a94561811506ca0b8c1df84d11b8233aa05dc0f1017503ce248850e81e309a477084a50112038c072cd5f0122127c573815702f6091404f800481c7022407192fd0dea07a2071c089005a02ec60581cd10e902ee07284a50176357c0eb888f14fe29a4577811504122b0a05dcd5f01ca075c24f80bb263a1c5434387130d2a1c248c880e314de054453640e381c62a545f5887c81c70f5c0718c2917d62a9a071c8910b72220a05dca5914aa21e47dd8a568113129424f802d0002022405d827116c6051482880f320460f840bd81551a1902ee24f84a500022b9c6af802d028212940008a93094a000404480bb158618d4273802d2616127c5738d5f05c60efc0718da906ca1b3c0d0843881c7022405d86350a02127c17a84a500022b9c01682e3077e0fa48b940bb894a0004577802d1abe1294000849f15ce050424f84a500022b9c6af802d017606846028bc918c208242ac8b7502c2321205dc4a50002038c05d8a9281c700042528ac2817700b4252849f00022b9c1df81af0ab2373c36886d30d261a748bf942505720da40788247199502262528d5f048a127c0bf81790002129424f802d000a02240ec80bb04e22d8c07940bb805a0004252849f02f2001404481d91abe038c8d580bb210907660028ae702d60cc458c8b2506ca094a0bcc49f08ae05f42528d5f048a00040028ae7013f027c4a6411d808626dc2698571023a058e021858701ee) (ReplayFast.packedGroup 6 0x4b45678187035e070406b8a6116da05020e0cacf03961c248c880771c9229d20d7c12d159e072c38586dd153606969fa8012830f061c0968acf004606942cc84cf028106960018219159e072c38586f1008209c40968ce309c63f242d881a5264a073a0d2c0030082138c7e48acf0b620694660932b039d06960968acf0b0a01040148b1d03ed061e09684a90082061c9d489d0830f01dc4f08f97159d04b656781cb0e12464403b8187025a06944f08e4913a1069656781cb008216c40a28ac9034a1c2c2c28e0b225904b60c380412752000c02081a5030e2b3c0e5870b0b6216142a084db1f922c740a2812d0c1906960c381af034a4ea402041af80ee29d456781cb0e1246447248a5e82b316c40ac8ac8834b000c0a18040830f000c02082710046061c21281a51a16331a0d2c003030e2b3c0208029084a09c40e5870b0dba342c6358cc90316004a0c3c18714be068633e8042830f008c2718acf03961c248c8870b0cd21b7403b8ac914ea010c55582790b2e4a3454d40778342061c03b8449159e00d4568854f027a348c58741a1959e061c03b85b503961c2c36e80410b1e293c5558e03153501de567818700822b2c0148aab00ee0f5454d418795922b3c01a8159828a010204bd2a10e1619a46b680970c51036615f80128083045c020801280ff000c998404180822b3c1ee807f1592024c3ae8a9b029204d41f9407f805a01fa020c94300922ae41e3804114ea221408788d680ff01fc2528ac90042037c009807f1286221406c8079022a0f6402488d681b3010453a407f808229d403c8885159e2a241eb807e81af00b45c640419abe035c56781cb006a2b442c2870d159a22144d880411535035e06c80d70946056421740d981ae004c00383df0482128c0ac894301be02bc024883d1cdd025e273809681af035c567817115922b34523802d00f2357c4d8803515a216144428a9b00821c342bb811681af001c1da801301b20f7c4428a47022e2aac55c84191b1e02dc35a89430c12035a06cc0d91571051e0108111894a2b2206cc013000e0ed40a38885148e045c0888f85016e1b4c30280d90092250a0b6c14f2825057e13f86710e6a1a8a0abd2a10e2a1a1c96993e917c5050627984d11402008c633412d969e288426b8a0081cb0394079cd830ad604fa072c0930122303c0ae40ad844a05c453c80e5027604cc1128091012603cc60780ad02e2050455e84b30446298a079c4f909be163c2138c2103aa1322072cfdd044a05c457140ad844a3f740b8809115c6172456e405185fe004a001c15700a234742a585470006344c00987d11a220be40b68d1880a302b40288003257638fa001c0030b463f1422180f280a302b400185470a960394028816d1c290146056805101cb000c2d180f280a3152c2a4854700262c2409d80ad00a2169429385ed0886019a056c0130a92151c2a582cf02be04b418382fd161239142218b1d01ca02b2096c0130a92152c167815f0a8e04b40b6c44307c1057e1c98309060638e2028c5490a960b3c71f80511c7637ea0abc5470a962baa096ce391c7a0c04688400382ae04b42a485470a96000c0ae8d010242283c1f38d1c82af14340af85ed0a92151c2a584a70006187c0ae8157059e05b41b78121027a09347b8416d825a004c2a485470a9627f45058a051412061c4ff415f802615242a5850d02be0b3c77e415f8a1a004c2a4854b0602177a096c549036605740d9812d0a1a057c2a485471a0204842cf821282bf004c2a4854b02ae353c183880282af15242a384a70a96055c6f1815f09320b546fc8e3d030a25c20afc0130a92152c2f041578026151c2a58301060e0c2c0ab83e71c8d055e2a3854b10ad04b62868e75036616942a485470a96111458e902319e637940e093550241041613c86de8107053c04140198a8a0692009c01309462a3c00c8d5f0259006600c81050085006600c893b0dd2057c0b688b7147d006600984a5151a150c0828019079e055a0afc16d0aae041409680190026129454682d30892068402184cf0bd6057c0c982ec834305b40828b2c82bf08ec582410582da068449d815f025a11f45368013000e08440828d270461057e49d8013094a0b4c54682890aae04b400c815f147e19f411d8d970ba1057e096816b04f6057c1168a57042a22920d0c013094a2a342248019034106961bb86a08343004c2528a8d02920f3c6cb8f12825b004c2528019079e2a3449d80c1135103e6912812c8153113c5d9401982da02a42018019002626a407c923f0b223fb207cc0a9135224ec20180130a8e29b425280f9151a08ec0d084e900861a344fb41a18aae060e2cc8d0f09d6381c39781830d3e31fa0afc27f042e05ac11640f98b26100c00c80130a8e4cc437e826b10d902a62018019002612945468449127602a42c992b30dfa29b413586bd08ce03e443e40a9815224ec00984a5151a057c144823b0415057e00984a5151a24ec83e86db0c9a28fc00984a5151a100c2a38a5714da35040218d0b04de21f474c84150f862a12054c93b002602a42528a8c8153100c00c801320fa376436d865f02be29b49598a568033004c252889709b6010c0548a8f09d2113400c8a6d09c626a45418a8d079e24ec0fa80c109720cf423340a98946004a00cc01909b6010a038c57f216d)) (q (ReplayFast.packedGroup 6 0x118c5158541023a3de40de411d80ae118c0d5811d14c220544e6409b81ca360c01440818e16072a014c09b0052045c0bb8081134e29bc0a58a7a82ef2a9c4de8ae902970364996408180ae052c2a7801307ba0afc0e59267010249ac385870914ca136c33491910129052e02b8f9714b1026e3488057013629bc52c8aa704f207d449e409b8296026c0bb8a7082972adc0e98ac481cb118c020409b80ae072c2798709082646447248a5a811b150430684f31ecd01ee06c846c80af015c0d5808d00f601e458e840f080a104401081e710dd01ee07284d500ae06ac50180e508c601ec07289dd07b6046404d40e580ae006c0c08149267a024a046d3a903f5015e02b826b0846051c9d4405788c603940a5805708c6023202bc02103fe072c385854110d61a4402b41ff8296135c231808d0eba073a0a5c14b09ae024c0a481cb0e1604d42a081f68297024c0a4813503961c2c2318a0f09ba07fc2e187dd10de052c4ff41ff94224d520fdc463026507de44d860c83eb4a8438a868726d626aa0ddc4d50375055617183bf05ea05520f9c3b90025011e1bb840d008d07ae137814683d33bd40edc4e302ad076626d813883af123424b80ec83a311bc07641cd894a0b3a0e0c305002503f607e8144837b109c0104003800650120dac00308c103a600180e8835f000c22e4199800636da0c5c0032061042e001810a80eb000c03a418780063f1a0afc003273905660018c1a82af000c585415380060b620a3c0031a15050e00181bc814b000c05241418006502a09cc0031f9104c60019406825b000ca00412980061b5a088c0031b7d03b6001853e816f370c43c4041816e004c020857102520b3c07683d105820442076c129148615c400980b7025a04a41678041049603b413d81f1226504b609480b70276323c2bc870b156e170c5534129800602dc00d8171008202442c7812905b21a42094c131025203b43258013016e04c409492a10e161b74384865f232219a402080ed02e2024415f8db108da1474096802103ce04e426f8095022e28ec13d8d6114b904e695087150d0e1c2c3348fdd134628ec96881b5271d04c600180b7008203b400d8171012250140988171099a135c26a8d7f00f60ac44e681eb13fd04c600180b70036109c010817101da004c0968837022e296452081eb153104b615f84090a2104a60018c8f008202dc094801b02e202442c782d90042162443089d28253010404880b702e2079c2b8824b01da330c70e81168223092c7af40ed816e004c02080ed172e4d3408840ed800602dc0b8804101da006a088c57313ba1c2c36e8a6f057e40ac23640b7808202dc53c40eda80a024205bca4b157a045c0f58a630006010405b80ad0286024205bc13b15c6292c0208a79002620ec09d80b70e1246446d340b78e46178a046c37f083a024c38084fc8083004c0948a4b0082167c001803502522b8c950870b0d5a1c3413684e31836008404680978a822a7c28f8f78811b000c13684e3183600840948153153e11fc5574041806a2b8c950870923221c2c35686690b0a01e41eb80411112167c10884e302de00842fb8aaf153e2ca415e91f90ff603b428f86b300df04e4531404180f20f5c01a8ae30082010c03789b527522704531406f800609bc10884e302de2c2c0104041800609bc2c784db17662c2c557802108fe2a7a012c27b004a2f4c42e4021804229d4020814700dd01060208097022e01bc003808d07c62b445238ab90eee1b2c52f408d822e01bc04b800707be004c0468b2b1312322c02480b70afe3a0a046ca9b00260af40378041084609bc04b800707be004c52389431572012405b837d011a3a1a06bc9030025025e03784a5012e004c5648a9b057e062c371868b01ae382c55591d31571035e0098ac9012e01bc06b8a9b0f8601e43db8ab881af29d4010c021022201ba059c00d163a0f2c1c74021800601bc0108ad10082250c05980df0026012406b8a5f04f204b44d8819905b104b60b6863f086d035e0018837008102ce4a1806f00422b4402080d7008602cc4d888072752049452f40b3825a297c0598a47001a01bc0108ad10b0a2a6c40a872d0b722ae2096c00300de0084568804126621b2c54d8aab277a100c2c2813081af000c037802115a21614020858f09462b2c06b89b10d1a293c2018a9b02622aaa06bc06f128600845688585146a0302059c94300de008456880970166010c06b82250082025c23e817f02d601bc0108ad104f6000c2c784e319e21a342318e51032243ba06bc9b11286376404bd3bd00dd01de1ec801280df0104567807715a201bc07e8ac915122b3c04b85510aea1c2c36e818b1535025e020807715a22b3c0378141008201dc5688acf00de03f45644077959e01042d880d7012e051459f812d171a01dc66285cf132901de567809700ee035c04880410b6205140968b3f171a085c5f0827b024e064c0af8256825b000c03b8097008216c456780d7012205145f08b3f04f6136c7e48cc1050e32ba04bc003159e01dc06b80910b1e010400d82d913622b3c03b80d70122136c0968a4714ea250c102814f012e055a096c003159e01dc06b80910082006c26d8fc914bd035e56785b10082072c385870d0de204b425480d709a605640e08a5f03a209ac10c8ce31c1605060148aca81af) (q (ReplayFast.packedGroup 6 0x1a2095c001025505860008ae682430004090415b800224c20a8c001207d052e0008c14827b00043e6413b800239e209bc001171104d60008c2a82670004484412f80022eaa093c001145904760008da4821b0004a1f410b80024e0a07bc001269503b6000930a81cb000456140bd80023152056c0011549025e0008c76812b000453f4093800229a2048c00114a102360008ab481130004598407b8002285203ac001195901ce0008b8280df00045774065800226ea02bc001111d0106000894c806b00044c6401f800223ca00dc001220100361bf8020800300042b8800d028a15c402084a6801b01042b88065094d000600d8057157a006c02b800d0002007c444930103961c4c34a806f004201cc20d807f0036015c000800d003e222401a8ae300de00840e587130d2a4c04039818704da29e47cb8a6280e7006c03c89231abe12ca037c1cb0e161b0400d840b1cba038424a4035801a028c01a81cb0e261a5400d888914f22af4215812f00f1007e00d801f00ae292c571803501590196051800c803f007c02bc00101c6003200fc00d0002010402b801b15ba292c05685cf00dd00060998001001a028c020802d263a1c4c34a813700260f5c00f8dcf1355007e00680410026028c016931d0e261a5438486b70e1604dc26d9303003e019427984d915422a5c3bc8c3a80cb00b409b801307ae00340518041263a1c4c34a84a900ca00840e28dcf153101962a78585005a04dc006929525d64ff4273934118762ec4441401f87ae2a9c44884d9003e30a40e7808d156e160c540404180ca127c020406580ea08642b6800d0df201cc24f800d0b1e137c093861f02a6019403d809280e701d410d8219001a01cc0d4812680f713041944073893e01d4006812700e6187c27b84df0ada042c03d823301121394049841f2392004c1b88e511205022600684f709be50b203dc61f09ee11646114075801a15b422c858f01da077c30f407383aa09c4049406582a605640ea8092801b00340328023252501962b8806500e6003403a807b03961c2c2a090f10c1901ee07e8b1c80eb01cc981816280e700b4006c073001a04ca039c06500e6006c5714073808601ec039800d00ca006c579809300ea13040f7809080eb4a84385801b00ea23740448f4881234a84385801b12020244086407b80e6138c950870d003609a40ac8097004101d600d807b11f101ce00d800d00e6242c950870b0a823e0c638407380ea01ca03dc01b0a823e0c62e4075a5421c4c34a801b022e3e1455e4073801a49a4006801b178213ca006c01b001a147c00d802103961c3403a400d801a16440a981cb0e2a1a1c039806500ae006c2cf809500f62b8a04ac01b14c501ee00d807b086e26d203dc01b14f101d62a08f79153d01ce006842300fe4ea2006c07b0f924cf4020800d0082072c38491910e1601ec0328075003615040488161003601ca048c01b0a3d01d60e587092322138c00d809b042201d40068021101605bc571407ba752167c0e5870b00f21c248c8806500362bcc2a08a2b0c1a01ce2078cd116de39245e1406588560194006815080cb062409d806501ee00d400d88db02f1019603980652752072c385801b0a8228ac9eb816080e7015409d406582a2072c386856b02761504032802100e601545154065827620ac049405780ca01ec048805700c2054202bc057129d024602b894f0146019202bc0650046015a03dc02300c9015e03285b10ae2051403d8057086225f4428885b09b213ca03dd2a10e16015c2c2854109122472032c01b128d015e03c81ed0037015c0e5870b0dba006c0d2804280af01ec049805700c901ee0e5870b0dba006c26a814900f500a64a88020803700a40488095003605c404981cb02921c2c36e8ea5017a19f45e340bd812a006c63d8170803700a404a84e302724cf400d409580ca00a404a809ba61a293a04ac0650052024453785f714b200840e5870b0d822a6443f875d20f1024604885db0122019401481cb0e261a545538079153204bc46d887e81234a843849191023a296404a8029051237a4048409580ca00a433e815a80cb00a403282970036000c0b8406583961c2c36e80bd029200a404d80650006181a032c065017a052454b813503961c2c2a084d503ed01960e5870b0dba02f40a4813b03762a9c0e5870b00ca02f40a486dd1d4a06ec537802909c61c248c886690086039452c8095032211a2072c67d0051026e0e5870b0dba02f40a48065013606ec53780bd0292072c38586dd013606ec09d8aa7017a026c07280bd0292072c38586dd013606ec75280290342072c38a868700f229645f5887e81cb072c38586dd029206ec0728079079a4a7c52c40e581ca00a204dc1cb0e1602f40a4809a817b00a404980650ae202f4a1a8152823b16e454c40bd817a04ec0e5870d0a8200847ec811d154e15040e5870d1fb229640328a97001a29bc1e6929e823b00a404980e584e23b8205ec029012609c40ed409b952e04d440a8aac80cb004c014826d03961c2c35686dd027a05240328147080607c4234809b0a3618ea04dc6dd08da020626a8a9680af06c4014c5b503f600a404d81cb0e1a020423185411456015c2c580e5102a3de405e802081cb015c04d80e50ad6020437889ab033e010a02bc09b03961c34040805714b2) (ReplayFast.packedGroup 6 0x4a084c301002503f6181801281ef0c1c0094045808a004a07ac30900250126024801281e70f4c00940ed85f6004a073c30b0025038e1e3801281bb0b8c009402188020082067c4290041032e20f80208177107401040b38b220082018c0110061028e25286fe8113129407e40238036006601184e7009a303400c404d8126013402a806f1abe02ec91d809504f2492c072404d809a164406580208047357c04a80bb247601bc02a80230042022403c80a3012602cc065c409015902ce13c85852701028e27180bb000201bc2c280550b2609a400c8ced025204e4610816108060a5409d8449032d022601180211abe025405d923b00de161402a81f904f609e40488de90125008e0448079004602b2044c0890086028c2c88d5f012a02ec91d806f00aa061c0a982690072024c13c8b048047103c04480430146357c04a80bb24760004037858500aa205401140a3a32a01ba044c5911abe025405d923b00de01542548019012609e40269195160901360d9803902a6013458e402380462c1202ac08900a9026e8f880408113022405684d501c60002044c04309a202b203ec07d0226000203ec01b028a015a030cd5f00ab019426c80ac809f06cc02081210249013604d8064807b006c0a240238e5a013200cc0430b0e008c000923b099e112c00c80390c1619dc0278193007a00840dc80ac807b357c00c803900460004021923b099e161c3058651012a138c1348159015a00f4745808c809f006c6af923b0b0e000426780390c1a1cb404a806f04d246fc10c8da7012100661348261009e097c010801b1abe0254134859309c604b401e808d019e010c0118001089601bc6f480910ab609ec00c821504c9013e06780430046000422584cf003601bc18a832b056a0ab49798de71bd20584298809125ca156c065404d84f248bc049867d012100e6056841700ad006e01c8e33003500e601c804d003612945154039803600e446d84a5059e17bc215828105ea0f8c0e0404d8036158c01c842b009a0224365819c809b10ac03c804d0036129402a80390bde013c46d8aaf0026045c54b81671561013e02a804f0b16006c00984a500c201f412c811712a625fa03ec01b094a018402a8013051226d408b882507b247c4342869528622a7a030c0610a860154027858b002601f408b8953135501f602a8013029e089c08b40618a860154027858b0026045c4a9893c809f0154026801b094a17bc02780f3022e298c08c89a514ca1af449b404f8036004c25280390bde163427182711622236c6f493df08062da45be8b7f0a660082026c01b002610ac252838b163a03cc03c83cb009a15142f78a6315ba162c38d86b71c6a2af200dc01b011205340308127015a013c2c58092809f006c044814d00c217bc0b0842b000211240908f13004f103c03c401b807203ac215826b0d96013c03e84e30046058c013800101ee16fc021801b09ce140c4679159044101f601c86cb04d617bc0b093a90146136c0008157015a023401085890f71015602a80950072357c0f1838d0111015601c80551ff60154271803904e2055c01088db002610ac538807d01ba039c05940dd86ee01e45788042816700e402a88db002601f435284e304e2055c0108a7106ee17bc215808914f629bc08480b280fb129453c405580aa1afc2528a7900aa03cc35f84a50ac6122c4f2863509ce01f40538b950db6193452a80dd134d01f62f78a7a80ab00e4044826b11824ea201cc14b002600e407a80ed0bde10ac0b084a7048a01540bf807d05ea0f848118fa282970594009814b007217bc21584a502fe01e45258add02d6055455e4165829600e407a80ed0bde05945378aa1148237644d54165802610ac98182bf08c6350c74e848b0085052e49e81650296004a0b2c041094a251a0a5c42b00f2052c3db8940829717bc4a440f580720224076834e807303b407a85ef00c2129c2bf803881eb17bc17a80ed00c210ac31a85010026057407a8398820702bc2598dc51f5503d608182b681db03b4245856b01ea0222076c5ef01da14c42b58563011205846af8263230a05c2076cd5f0856052c044814d06e2004c2f782f500fe008c076818f19f5053601190108297008c8088043022e17bc17a842b1abe004c2c3802300f20f640a6809f02ca0b8c5398abd0296220a0b2c58714f62b74445814b8a86133c2088ba11f21027e842857f212902262158089013e17bc2b182f5002612942c6814b2366045c1a281b51eaa0dc40df414b8486070c044414982ba004c6de834501320592076c1bf0381027e7198089815a17bc0bf814901da028c011801300aa06b42f781610856022415e809f02a2434c23b909e8113058401a808902d60bd40a583e1204643e20a4c5ef02c203b4051802300aa0524828817d035a10ac04f815120460f8486b40ed8bde0584000923b09aa05e40908d5f01da01040488093012a162c3304179800213542f78161089210ac03c8093081e142a076c42b0b1a2c7452780ec82ef0d940094171848a027c002416f89c629f2089c4d5015901a61158012807b0a240898043004648ec00084cf0136161c076816f007a01a20b7c3b52722045a034c0430b0e03b4308868f00d100060008ae082c700040f4409f8002027a03ec00100f90216000808480b3000402c40698002)))) (q (q (ReplayFast.packedGroup 6 0x17408b803d1f7a011c0248e6e808f007c9b7403d8002007c01880af000e0f8c02e8117059e39bc2508049129246ac4a080dd1f7d00c650681a3000100a62528aae803f0004003857f003e00f40148d35000200a4003801f073609b410786fd03ba0a72014c0290002001c00f839b1ad209b425284e3042205bc0a080308053048c000801f000e128c8d584a50291007e0008047005203fc00f40478002001c2bf84a3007a2bf4179812301ad00f600080070afe083c5d985070002001c2bf84a3007a010617a80d6807b0004003839f009500e617980d6806b00d401c8eeb01ea458201cc0ed02263bc201ad15b1dd203f48ab4033839a0002016c4a30001009e210801f0175008e2528000803f006c1cb4019803e000421083df0946129425b86ff0a5e006200fc00108420f7c1d480b502e614bc2518019833605ec7d34001804600cc04a8001005a006c03780270032007c05d800d1fe200e402a80e5015a01e40b18058804f006c01a8000803300f4000c023024e006401380970b12010400040278032009c011806d015a04a403c800101b2049c2a1817700b5009e0118127003604bc00f800d003200040238fc1057204ec00c80270159011e093801b025e000401c8041815a036409d402589aa011a00cc01b00ae0134034801b00e601bc00c8065009e006c037807100a60064032807300d2136c03a813708b204840208025012101d603880e50036053403780530002058474a92150db5014e00f84cd010a014c093407380ae024a038c057007201a4000854300aa053403d4057804601b401c81270002150c0a58057015a053403280bd008101a6019809480c30acc3f0405982ee01a2027c04f00850136019806f012a09e40494033803601340678d5f00ca007c0268421005a000403880390066099c0a38043089604840a6805908d602b2019c04d00e2039401980730df215b40304073809a01c4016800101ca0dec021809300ae038436280ac80e300b400f842104de04940f5811702ba04840d6810d00820124757406180de024c048805704fe2c5a02dc0390b0a01a40958da0809b01c400f8d5f00e6027421281eb02ba0484021800100c2013475286e50ca605440e4805b035a007c1f4935f192202a2039c0ad00e2000400f8d5f00c203640ad4071893e00ca026cd5f00c9011e06c88bc8067357c253801f008e01340f08033011202aa026c4a7003e00f427080d505e6011c00d8111005a058490d80e501ba4d7c05680650072136403c805902ee351c1f74047803e129c016804707d20562023c01b094e00d60168396803f006c01a804d013a04bc8ac8055011a01e4811801f008e02b200fc01f006a013458e9159003601bc02a90c30ca202346af80b3019607ac59080430002048468180ac809b02bc01a811d163a01541f290231f5635cc09e8727026500d601a801f084609bc083802d003e357c0ae8121022e48d416b814d011d00d6016801f1abe0574090805d026a0b3c0578fac803f006c04a801f009a01cc01a801b00320194037915900aa2c742c2860d0cfe01f4049404d80f22c748ac805500ae0454038401f811a025400f915900360154037804d012609e403a80ac80fb10dc020407b803601bc049814b005a182c328807d143d01d60a5801b00de00b420980c6809b006c00c8065029600b4000806d0072015c305852b025a02b200fc095011a006c00f8073006a04bc8ac8055012601bc026827900ca02b420991a9008100d61358124803f456402a8023003e01e400d806f00ae01942c28e93022a026a00fc01f005a000416280ac803f008c01c915900f6007c0608aad006a006c03a802d0002456404140c180aa006c03a85850c1a19fc08a91f1006902f60a7801b018227640aa810a810702f403d8a710106007a092c593162601b208fc11f1dba042489e411f824a03dc76f410b8086042c08f4165a266044c89a415b8072006c0008e9d0086136c09d81118b1204bc05d8110828b4c441d0413b824246ea09bc61f049e008c2b6830e80fb000402a807c818f000402a860b0ca2174403ec51308c901ce03980eb00f901ce04a80cb084616242129159015a006c039809d018e04ec5308137008d04ee13c806e818f031c0374073815a10948ac809d019601cc538807504f2031e20185d10dce1624201871b2322174428a84030b52469c36a85bb09ce34c4021409d80360514036407180de01e481187e080db1b2c038800100da2c7481180e50276023471386b10ca23634020408fa0ce3ad40638fea80e3076401193a880db008c032405d9abe01b402e802d023a001c047815d1b8a0474167819100e101b604e8423185d017604e805d084230ba02ec0ff022e01746af806d005a04840ae8f5302b60124759405d81fe0a8c01680ff1abe05740908249000202b406c8065024e15b40b3846d0dc61b9433d865300ba31ec37c405d81fe00b400080d91abe049c036804302ca01740c681c9096a3d620b3c09d09ee139c07f80e5005a0004021844b084202b486a833f001a00820b2c0ff00ad058e02b8059022a34b20acc00d01760e8a04bc4050812025a0abc4b101fa34320aac3150c3e05820a6c0ad005a0364000414b8b0a16240de806e825b0cdc0204129803601ba04dc67f0135004e1898012824b0be4009411385fa) (ReplayFast.packedGroup 6 0x81c08c8043038e01e400180130051001e0078557000a001c13c8182800f0004201807f14b61584203800680132244003c0b3000d00160118005005a0182002c001022e01a4079805d00ad0006000801f043200c411f802d01dd000600d800d002a00dc019802700020e840028009003201e2004c063001606ba002c033004e00041d0801525760034031801f00da143400e86ed0016008c01685010dfe02940bd80050aca055c55f801700be3af2002c11700560322000c00d000200641cb4001803e01b400a85350a7a06645278033004605742868501005a3e9c8cf817b002200040358005006a0084039809901420a2c1288f9304f200244ea40218636037a006c01f0176003401080bb001a00cc34d83a1016601b4153821d03a2014a00ac037002a01e201bc03326ae007c2f38431072e009c0368431001a0e8434d8067054e087411f804d0071005621080590889003e00f8009822e003c004802301c6005c0ae8033063500260078b2d006611f4004802309b602640ae801521920bdc10c8036802b00cc23e84e709023a5c8534009801e2cb4019802302ba00f400480491d7600544d2814f14c50056011815d0066012475d847d043200dc03280168013139c59684db006611f40208219006e00240258481002a3b1a01bc58f0062057a004c0450082003c011815d09d200dc01d8b2d09b6003c011815d0066013c27784f108fa002486481b725023e0406690f8801300ec019847d09ce1204084801505a2143486f800920e5005600a817a808324dc01ec00f00460574596803309d211f412782f7007a09e4039805b219100f60198ef1009211f417b802302ba011401bc03308fa01448b090c50a1a120489090f30ce6349c887400f89ce13c427784e9009e2cb40078037022e00cc23e806f009200f40208ef0807b03cc03b8079000600f4014406f89ce2cb427884ef09d2013c01b8940808309e402b403789be045c019847d01ba038c17a8065007601240228e9721f206cc019885900824442007c4e708fa13c4277804f165a045c03780dd0066137c17a80650076012402280e3036613a401b8e9721f221640079110806f038c01b4041801e00de28680d10081003e011800f006e432407c8f8080df2cb433e8a5c80cb03740718efa80bf3ab42408eb680bb0174078806480b7037402b404f844a007a01bc037173d00160488004809b023c002404b81120012020c087000900e60a180048067016c002403180da007a015cf9300f5007e0188004801f001402d81c0800b006c045800f0056001400f402b805a0bd200fc44301ad00160078005010600ca007c02d01160f8c002806d072e02cc006818b046d001e0658080800b00b400280070036008c0078259129e161400f802b125600e40208b1d12e2183485b872d017201cc99489408083006c365808505ea013a01cc0230036001404582cf0d960e7c08b8085114500ae011820f01d606cc5278081059e25c476e802b0202395c6778f6c8057402c76e8fbd0186045a00fc0070046130424d83710071003e011800f0982126c01c800706e1003e002802302fe083c6fa800f1ca20204038400f82fe37d42868040800b00b4045800f000e008c0ba817315fa0e7c35c817d05e6035c025801f000a01d402f81850055003e00383e30115001e215808b00b2001c057834501bd001e003806f001e0132037c0070a0e04e2027c1651db5001e0458443009e0134037802d085646ac03e8edf000e3b6a03ec42b0092042403e913480df022c026811f041e01bc07482ee809f024c027804c8127110c045404f8116045c107842b001e021476d88a301ee013c899400f811601640ba923513ce003c0458059246a02c4177811e80a3025404980e700a23baa04aceef22be03f48b340939de204248b040918122024c04a808c802b005400880bf034e131a04ac113010d024e07680f51da90246769912301fa4492047c23303ad00060518000800f001c0fe405f800e017a046c0fb000102260ca8000810f1bac0004085800e18da041c84500010206588800080fb001c1d6407b800e180203ac0070f6101ce00380a680e3001c109406f8af60002036c567000101a60038a7080cb001c5374061800e29ea02ec00714f1016e2bf800080b30f7c0004057800e29ca009c0f327ce004a02ac0d3127900a6014888080a7009c006814502b101360268116809f3d546de80010af611bc098404d83ca421a025c001076a15fc04f88d70226420a023c049022d00f6000842107be045c25284b70a5e14f40cd800107be03140b98bd48063001c1214029800e29c40188029155a00f412a8a42807b006c55b402988562adc0188a43000e29c4554827b0052150c44d8f15152d00a60148000806324fc0038a71022e043c000803d155a1294215889b1552011c557804b0f9600c405b404b88562adc0038a71022e296c071804901b64e942e64047800212945578aa9008e00042b3813e808f000410c8593094a159c251815f0cfa39c40ae8047015e41ac7ce906901c6021a023c0010afe419201ec001000e226c5548a710862045415980af07c63eac6e5801b094a1f2c08180610412133c1fa8dc30cfa4ab2018c0070b0a150c53880810209007e17a90b9216e044c75940078002001c2bf8001003e00c4057800707c6)) (q (ReplayFast.packedGroup 3 0x3cc00486b10ca2002a004c00100362adc7fe941d0011002e7018aa6800f000400d8003156e4f9c00289bd008e002a001c001005a001408b8049000600344d68ab1000e41f2006c003003e045c024802d000a4f9c079800b136e11242ab800f001a1a44232400d822e001436d86e323221a2c2db941d04f221ac99e89a480173634003c63d02d9000e000802d00062cdc000811715624f9c07985851012135455040038002007c0028585000e000c13c8025152e4f9c74e80430cfa2962001c0010aae112400780051a1e1cbc34f8483005e12140b4803f0e6a1a1c3498007022e01242c28543004a2c1408d828f099e) (q (ReplayFast.packedGroup 2 0xb456e400580660004002800b040a002403c80070006008c4da81170092179c0a98dc5015e39da005c00900f210ac003800300462b8c0078117009202342818f02801300040018023155e006c5718abd001e0edc08b40078002000c0118aaf022e0ef455e40038002006c0168003156e2ba49f38007022e) (ReplayFast.packedGroup 0 0x400d8023000624fc4a3894f0b0a25040f9837500a9000e00280030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33567 : (runProg 6 (evenMask 217) (s33567,get4 s33567 0) p33567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h79 h84 h90 h100 h102 h107 h111 h116 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u80 := (R u111 (R u79 (R u71 Z740 71) 79) 111)
  have u77 := (R u111 (R u79 (R u71 Z746 71) 79) 111)
  have u75 := (R u111 (R u79 (R u71 Z749 71) 79) 111)
  have u95 := (R u111 (R u79 (R u71 Z751 71) 79) 111)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u68 := (R (R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84) u100 100)
  have good : Claims4 f s33567 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4799 u76 76),(R Z7241 u75 75),(R u1 Z5 1)⟩,⟨Z1182,(R Z5260 u102 102),Z1182,Z1182⟩,⟨(R Z2346 u77 77),(R (R Z5658 u100 100) u102 102),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3427,(R Z6460 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4942 u26 26) u90 90),(R (R (R Z7444 u28 28) u80 80) u95 95),(R u7 Z340 7)⟩,⟨(R Z1574 u15 15),(R (R Z5351 u26 26) u90 90),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2632,(R Z5743 u102 102),Z2632,Z2632⟩,⟨Z3616,(R (R Z6753 u68 68) u75 75),Z3616,Z3616⟩⟩,⟨⟨Z696,Z5030,Z7622,Z696⟩,⟨Z1825,Z5427,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z5974 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3833,(R Z6874 u68 68),Z3833,Z3833⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5143 u84 84) u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2117 121),Z5547,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3120 u128 128),(R Z6192 u75 75),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4347,(R (R Z7043 u28 28) u75 75),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4841 u76 76) u100 100),(R Z7279 u75 75),(R u1 Z37 1)⟩,⟨(R u121 Z1280 121),Z5286,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),(R (R Z5676 u100 100) u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R Z6554 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z461 u26 26),Z4962,(R Z7491 u28 28),(R Z461 u26 26)⟩,⟨(R u1 Z1663 1),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2694 116),Z5773,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3677,(R (R (R Z6784 u68 68) u80 80) u95 95),Z3677,Z3677⟩⟩,⟨⟨(R Z782 u15 15),(R Z5059 u84 84),(R Z7701 u95 95),(R Z782 u15 15)⟩,⟨Z1888,(R Z5457 u102 102),Z1888,Z1888⟩,⟨(R u57 Z2948 57),(R Z6028 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3876,Z6900,Z3876,Z3876⟩⟩,⟨⟨Z1054,(R Z5192 u84 84),Z1054,Z1054⟩,⟨Z2183,Z5573,Z2183,Z2183⟩,⟨(R u126 Z3199 126),(R (R Z6260 u77 77) u95 95),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4623,(R (R Z7072 u28 28) u80 80),Z4623,Z4623⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4869 u76 76) u107 107),(R (R Z7322 u28 28) u77 77),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1427,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1427,Z1427⟩,⟨(R u111 Z2482 111),(R Z5700 u100 100),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3512,Z6626,Z3512,Z3512⟩⟩,⟨⟨Z547,(R (R Z4991 u100 100) u102 102),(R Z7530 u28 28),Z547⟩,⟨Z1726,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1726,Z1726⟩,⟨Z2755,Z5817,Z2755,Z2755⟩,⟨Z3735,(R Z6810 u68 68),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z7743 u28 28),(R u65 Z853 65)⟩,⟨Z1936,Z5487,Z1936,Z1936⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6068 u95 95),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4071,(R Z6931 u77 77),Z4071,Z4071⟩⟩,⟨⟨Z1095,Z5209,Z1095,Z1095⟩,⟨Z2248,(R Z5601 u102 102),Z2248,Z2248⟩,⟨Z3317,(R Z6321 u80 80),Z3317,Z3317⟩,⟨(R Z4746 u76 76),(R Z7132 u28 28),(R Z4746 u76 76),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨Z269,(R Z4914 u84 84),(R Z7398 u80 80),Z269⟩,⟨(R (R Z1497 u77 77) u95 95),(R (R Z5333 u26 26) u90 90),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨Z2556,(R (R Z5723 u102 102) u107 107),Z2556,Z2556⟩,⟨Z3574,(R Z6724 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z609,(R Z5008 u102 102),(R (R Z7588 u28 28) u95 95),Z609⟩,⟨Z1771,(R (R Z5406 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5871,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3780,(R (R Z6842 u28 28) u68 68),Z3780,Z3780⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5116 u84 84) u102 102),(R Z7778 u95 95),(R Z915 u90 90)⟩,⟨Z2032,(R Z5525 u100 100),Z2032,Z2032⟩,⟨(R u57 Z3034 57),Z6124,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4259 u26 26) u90 90),Z6967,(R (R Z4259 u26 26) u90 90),(R (R Z4259 u26 26) u90 90)⟩⟩,⟨⟨Z1121,Z5239,Z1121,Z1121⟩,⟨(R (R Z2289 u100 100) u107 107),Z5626,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3373,Z6380,Z3373,Z3373⟩,⟨(R Z4778 u76 76),(R (R Z7201 u75 75) u80 80),(R Z4778 u76 76),(R Z4778 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4813 u76 76),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u1 Z16 1)⟩,⟨Z1203,(R Z5264 u102 102),Z1203,Z1203⟩,⟨(R u62 Z2356 62),(R (R Z5663 u100 100) u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,Z6474,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4946 u26 26) u90 90),(R (R Z7449 u28 28) u80 80),(R u7 Z344 7)⟩,⟨Z1606,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u116 Z2640 116),(R Z5752 u102 102),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3620,(R (R Z6758 u68 68) u75 75),Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u77 77) u80 80),Z5035,Z7639,(R (R Z702 u77 77) u80 80)⟩,⟨Z1833,Z5433,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z5988 u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3858,(R Z6886 u80 80),Z3858,Z3858⟩⟩,⟨⟨Z982,(R Z5149 u84 84),Z982,Z982⟩,⟨(R Z2131 u107 107),(R Z5557 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6200 u75 75) u95 95),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨Z4391,(R Z7049 u75 75),Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4848 u76 76) u100 100),(R (R Z7293 u77 77) u80 80),(R u1 Z41 1)⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z5681 u100 100),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3475,(R Z6576 u95 95),Z3475,Z3475⟩⟩,⟨⟨Z484,(R Z4968 u102 102),Z7506,Z484⟩,⟨(R u65 Z1694 65),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,Z5784,Z2719,Z2719⟩,⟨Z3696,(R (R Z6789 u68 68) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R Z5066 u84 84),Z7714,(R u1 Z814 1)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5464 u107 107),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2953 121),(R Z6038 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3880,(R (R Z6907 u28 28) u75 75),Z3880,Z3880⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2188,Z5583,Z2188,Z2188⟩,⟨(R u126 Z3207 126),(R Z6276 u77 77),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4667,(R Z7077 u80 80),Z4667,Z4667⟩⟩⟩,⟨⟨⟨Z161,(R Z4884 u76 76),(R Z7346 u77 77),Z161⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5320 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),(R Z5707 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z6652,Z3521,Z3521⟩⟩,⟨⟨Z553,(R Z4995 u100 100),Z7548,Z553⟩,⟨Z1738,(R (R Z5391 u26 26) u90 90),Z1738,Z1738⟩,⟨Z2769,Z5828,Z2769,Z2769⟩,⟨Z3741,(R Z6818 u68 68),Z3741,Z3741⟩⟩,⟨⟨Z864,(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z7750 u28 28),Z864⟩,⟨Z1947,Z5502,Z1947,Z1947⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6076,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4087 u107 107),(R (R Z6937 u80 80) u95 95),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨(R Z1101 u30 30),Z5222,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2252,(R Z5606 u102 102),Z2252,Z2252⟩,⟨Z3326,(R Z6332 u80 80),Z3326,Z3326⟩,⟨(R (R Z4754 u76 76) u84 84),Z7148,(R (R Z4754 u76 76) u84 84),(R (R Z4754 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4920 u84 84),(R Z7404 u80 80),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1535 126),(R (R Z5338 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2584 u52 52),(R Z5727 u102 102),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3591,(R (R Z6732 u68 68) u77 77),Z3591,Z3591⟩⟩,⟨⟨(R Z625 u15 15),Z5013,(R Z7592 u28 28),(R Z625 u15 15)⟩,⟨Z1782,(R (R Z5411 u26 26) u90 90),Z1782,Z1782⟩,⟨Z2836,Z5902,Z2836,Z2836⟩,⟨Z3786,(R (R Z6848 u68 68) u95 95),Z3786,Z3786⟩⟩,⟨⟨Z924,(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z7793 u95 95),Z924⟩,⟨Z2052,(R Z5532 u102 102),Z2052,Z2052⟩,⟨(R u121 Z3055 121),Z6138,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4275 u26 26) u90 90),Z6986,(R (R Z4275 u26 26) u90 90),(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨Z1126,Z5243,Z1126,Z1126⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5633,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3380,Z6404,Z3380,Z3380⟩,⟨(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z7205 u28 28) u75 75),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4829 u76 76) u107 107),(R (R Z7253 u28 28) u75 75),(R u65 Z22 65)⟩,⟨(R u120 Z1223 120),Z5271,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2364 62),(R Z5667 u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,Z6508,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4951 u26 26) u90 90),(R Z7464 u80 80),(R u1 Z398 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R Z5759 u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3653,(R (R (R Z6769 u28 28) u68 68) u77 77),Z3653,Z3653⟩⟩,⟨⟨Z771,Z5040,Z7669,Z771⟩,⟨(R Z1843 u52 52),Z5439,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u57 Z2938 57),(R Z5998 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3862,Z6890,Z3862,Z3862⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5163 u84 84) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2159,Z5562,Z2159,Z2159⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6220 u75 75),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4523 u102 102),(R (R Z7058 u28 28) u77 77),(R Z4523 u102 102),(R Z4523 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4853 u76 76) u102 102),(R (R Z7300 u77 77) u80 80),(R u65 Z68 65)⟩,⟨(R Z1365 u28 28),Z5303,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z5687 u100 100),Z2454,Z2454⟩,⟨Z3498,(R Z6584 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4980 u102 102),Z7515,(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z5377 u26 26) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R Z5794 u107 107),Z2731,Z2731⟩,⟨Z3712,(R Z6795 u68 68),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z828 1),(R Z5071 u84 84),Z7729,(R u1 Z828 1)⟩,⟨Z1925,Z5471,Z1925,Z1925⟩,⟨(R u121 Z2957 121),(R Z6044 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3884,(R Z6919 u77 77),Z3884,Z3884⟩⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5200 u26 26) u90 90),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R Z2212 u47 47),(R (R Z5589 u100 100) u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3211,(R Z6300 u80 80),Z3211,Z3211⟩,⟨(R (R Z4733 u76 76) u84 84),(R Z7097 u28 28),(R (R Z4733 u76 76) u84 84),(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨Z166,(R Z4904 u84 84),(R (R Z7364 u77 77) u95 95),Z166⟩,⟨Z1459,(R (R Z5325 u26 26) u90 90),Z1459,Z1459⟩,⟨(R u121 Z2535 121),(R Z5712 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z6688,Z3531,Z3531⟩⟩,⟨⟨Z561,(R Z5000 u100 100),(R Z7568 u28 28),Z561⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5396 u26 26) u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u62 Z2780 62),Z5842,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R (R Z6829 u28 28) u68 68),Z3759,Z3759⟩⟩,⟨⟨(R Z885 u26 26),(R Z5088 u84 84),(R Z7758 u28 28),(R Z885 u26 26)⟩,⟨(R u7 Z1981 7),Z5511,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6084,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z6942 u80 80),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨Z1105,Z5227,Z1105,Z1105⟩,⟨Z2256,Z5612,Z2256,Z2256⟩,⟨Z3341,Z6352,Z3341,Z3341⟩,⟨(R (R Z4761 u76 76) u84 84),(R (R Z7181 u75 75) u77 77),(R (R Z4761 u76 76) u84 84),(R (R Z4761 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4927,(R Z7417 u80 80),(R u7 Z305 7)⟩,⟨(R u126 Z1546 126),(R (R Z5342 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2590 116),(R Z5732 u102 102),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3596,(R Z6741 u68 68),Z3596,Z3596⟩⟩,⟨⟨Z656,Z5017,(R Z7599 u95 95),Z656⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5418,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2843,Z5934,Z2843,Z2843⟩,⟨Z3803,(R (R Z6852 u68 68) u95 95),Z3803,Z3803⟩⟩,⟨⟨Z940,(R (R Z5132 u84 84) u100 100),Z7822,Z940⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R Z5537 u102 102),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u103 103)⟩,⟨Z3071,Z6150,Z3071,Z3071⟩,⟨(R (R Z4287 u26 26) u90 90),(R Z6995 u28 28),(R (R Z4287 u26 26) u90 90),(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1135 7),(R (R Z5249 u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2313,Z5646,Z2313,Z2313⟩,⟨Z3386,(R Z6416 u95 95),Z3386,Z3386⟩,⟨(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R Z7216 u75 75),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4837 u76 76),(R Z7268 u75 75),(R u65 Z33 65)⟩,⟨(R u121 Z1274 121),(R Z5280 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2370,(R (R Z5672 u100 100) u107 107),Z2370,Z2370⟩,⟨Z3454,(R (R Z6534 u28 28) u95 95),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z422 65),(R Z4955 u102 102),(R Z7474 u80 80),(R u65 Z422 65)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R u116 Z2649 116),Z5768,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3663,(R (R Z6779 u68 68) u80 80),Z3663,Z3663⟩⟩,⟨⟨Z777,Z5053,(R Z7690 u28 28),Z777⟩,⟨Z1874,(R Z5452 u100 100),Z1874,Z1874⟩,⟨(R u57 Z2943 57),(R Z6010 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3868,Z6894,Z3868,Z3868⟩⟩,⟨⟨Z1044,(R Z5171 u84 84),Z1044,Z1044⟩,⟨Z2171,Z5567,Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R Z6244 u77 77),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R Z4551 u102 102),(R Z7063 u77 77),(R Z4551 u102 102),(R Z4551 u102 102)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4861 u76 76),(R (R Z7310 u28 28) u77 77),(R Z87 u68 68)⟩,⟨(R Z1389 u95 95),Z5312,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z5692 u100 100),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3505,Z6602,Z3505,Z3505⟩⟩,⟨⟨(R Z514 u15 15),Z4986,(R Z7524 u28 28),(R Z514 u15 15)⟩,⟨Z1712,(R (R (R Z5382 u26 26) u90 90) u107 107),Z1712,Z1712⟩,⟨Z2740,(R Z5809 u107 107),Z2740,Z2740⟩,⟨Z3719,(R Z6801 u68 68),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z7736 u28 28) u95 95),(R u65 Z845 65)⟩,⟨Z1930,(R Z5476 u107 107),Z1930,Z1930⟩,⟨(R u121 Z2961 121),Z6056,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3983 u76 76),(R Z6925 u77 77),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨Z1080,(R (R Z5204 u26 26) u90 90),Z1080,Z1080⟩,⟨Z2244,(R Z5596 u100 100),Z2244,Z2244⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z6311 u28 28) u80 80),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩,⟨(R (R Z4739 u76 76) u100 100),Z7124,(R (R Z4739 u76 76) u100 100),(R (R Z4739 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4909 u84 84) u100 100),(R Z7377 u77 77),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1470 u30 30),(R (R (R Z5329 u26 26) u90 90) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2544 121),(R (R Z5717 u102 102) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,(R Z6717 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R Z571 u28 28),(R Z5004 u102 102),(R Z7578 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1764 u100 100) u102 102),(R (R Z5401 u26 26) u90 90),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u62 Z2792 62),Z5852,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3764,(R Z6835 u68 68),Z3764,Z3764⟩⟩,⟨⟨Z909,(R Z5101 u84 84),(R Z7770 u95 95),Z909⟩,⟨(R u7 Z1993 7),Z5517,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),(R Z6108 u77 77),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4227,Z6958,Z4227,Z4227⟩⟩,⟨⟨Z1112,Z5234,Z1112,Z1112⟩,⟨Z2260,(R Z5618 u107 107),Z2260,Z2260⟩,⟨Z3355,(R Z6368 u95 95),Z3355,Z3355⟩,⟨(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R (R Z7192 u28 28) u75 75) u80 80),(R (R (R Z4768 u26 26) u76 76) u90 90),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4938 u26 26) u90 90),(R Z7430 u80 80),(R u7 Z336 7)⟩,⟨Z1557,(R (R Z5346 u26 26) u90 90),Z1557,Z1557⟩,⟨Z2605,(R Z5737 u102 102),Z2605,Z2605⟩,⟨Z3611,(R (R (R Z6748 u68 68) u75 75) u77 77),Z3611,Z3611⟩⟩,⟨⟨Z667,(R Z5023 u107 107),Z7614,Z667⟩,⟨Z1819,(R Z5422 u107 107),Z1819,Z1819⟩,⟨(R u120 Z2853 120),(R Z5960 u68 68),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3823,(R Z6864 u68 68),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5138 u84 84) u102 102),Z7845,(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2093 57),Z5543,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6176 u75 75) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4299 u26 26) u90 90),(R Z7004 u95 95),(R (R Z4299 u26 26) u90 90),(R (R Z4299 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1145 7),(R Z5256 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2320,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2320,Z2320⟩,⟨Z3415,Z6430,Z3415,Z3415⟩,⟨(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z7227 u75 75),(R (R (R Z4794 u26 26) u76 76) u90 90),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4800 u76 76),(R Z7242 u75 75),(R u1 Z6 1)⟩,⟨Z1187,(R Z5261 u102 102),Z1187,Z1187⟩,⟨Z2348,(R (R Z5659 u100 100) u102 102),Z2348,Z2348⟩,⟨Z3428,Z6462,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R Z7445 u28 28) u80 80),(R u7 Z341 7)⟩,⟨(R Z1577 u15 15),(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2634 u52 52),(R Z5746 u102 102),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3617,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3617,Z3617⟩⟩,⟨⟨(R (R Z699 u77 77) u80 80),Z5031,Z7623,(R (R Z699 u77 77) u80 80)⟩,⟨Z1827,Z5430,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z5976 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3835,(R Z6880 u68 68),Z3835,Z3835⟩⟩,⟨⟨Z971,(R (R Z5144 u84 84) u102 102),Z971,Z971⟩,⟨(R u121 Z2119 121),Z5549,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3124,(R (R Z6194 u28 28) u75 75),Z3124,Z3124⟩,⟨(R Z4375 u100 100),(R Z7046 u75 75),(R Z4375 u100 100),(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4842 u76 76) u100 100),(R Z7282 u75 75),(R u1 Z38 1)⟩,⟨(R Z1282 u90 90),Z5288,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2390 126),(R (R Z5678 u100 100) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3471,(R Z6555 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z462,Z4965,Z7494,Z462⟩,⟨(R u1 Z1666 1),(R (R (R Z5369 u26 26) u90 90) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5777,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3689,(R (R Z6786 u68 68) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R Z783 u15 15),(R Z5060 u84 84),Z7705,(R Z783 u15 15)⟩,⟨Z1894,(R Z5459 u102 102),Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z6030,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3877,(R Z6903 u75 75),Z3877,Z3877⟩⟩,⟨⟨Z1056,(R (R Z5193 u26 26) u90 90),Z1056,Z1056⟩,⟨Z2185,Z5577,Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R Z6264 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨Z4627,(R (R Z7073 u80 80) u95 95),Z4627,Z4627⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4874 u76 76) u107 107),(R Z7326 u77 77),Z158⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5317 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2485 111),(R Z5701 u100 100),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3515,Z6632,Z3515,Z3515⟩⟩,⟨⟨Z548,(R Z4992 u100 100),(R Z7533 u95 95),Z548⟩,⟨Z1727,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1727,Z1727⟩,⟨Z2761,Z5822,Z2761,Z2761⟩,⟨Z3737,(R Z6811 u68 68),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z7744 u28 28),(R u65 Z854 65)⟩,⟨Z1937,Z5489,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6070,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4073 u100 100),(R Z6932 u80 80),(R Z4073 u100 100),(R Z4073 u100 100)⟩⟩,⟨⟨(R Z1097 u30 30),(R Z5210 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2249,(R Z5602 u102 102),Z2249,Z2249⟩,⟨Z3319,(R Z6324 u80 80),Z3319,Z3319⟩,⟨(R Z4747 u76 76),(R Z7133 u28 28),(R Z4747 u76 76),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨Z270,(R Z4916 u84 84),(R Z7400 u80 80),Z270⟩,⟨(R Z1498 u77 77),(R (R Z5334 u26 26) u90 90),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2560,(R (R Z5724 u102 102) u107 107),Z2560,Z2560⟩,⟨Z3575,(R Z6726 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R Z620 u15 15),(R Z5010 u102 102),(R Z7589 u28 28),(R Z620 u15 15)⟩,⟨Z1773,(R (R Z5407 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5878,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3782,(R (R Z6843 u28 28) u68 68),Z3782,Z3782⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5120 u84 84),(R Z7781 u95 95),(R (R Z916 u84 84) u90 90)⟩,⟨Z2035,(R Z5528 u100 100),Z2035,Z2035⟩,⟨(R u121 Z3045 121),Z6128,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4263 u26 26) u90 90),Z6976,(R (R Z4263 u26 26) u90 90),(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨Z1123,Z5240,Z1123,Z1123⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5627,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3375,Z6382,Z3375,Z3375⟩,⟨(R Z4779 u76 76),(R Z7202 u75 75),(R Z4779 u76 76),(R Z4779 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4825 u76 76),(R (R Z7249 u28 28) u75 75),(R u1 Z17 1)⟩,⟨(R Z1205 u56 56),(R Z5266 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2358 62),(R Z5664 u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z6476,Z3441,Z3441⟩⟩,⟨⟨Z387,(R (R Z4947 u26 26) u90 90),(R (R Z7452 u28 28) u80 80),Z387⟩,⟨Z1614,(R (R (R Z5356 u26 26) u90 90) u100 100),Z1614,Z1614⟩,⟨(R u116 Z2642 116),(R Z5753 u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3633,(R (R Z6759 u68 68) u75 75),Z3633,Z3633⟩⟩,⟨⟨(R Z703 u77 77),Z5036,(R Z7648 u28 28),(R Z703 u77 77)⟩,⟨Z1836,(R Z5434 u107 107),Z1836,Z1836⟩,⟨(R u120 Z2920 120),(R (R Z5990 u28 28) u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3859,Z6887,Z3859,Z3859⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5151 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2136,(R Z5558 u107 107),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6208 u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨Z4399,(R Z7054 u77 77),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4849 u76 76) u102 102),(R (R Z7294 u77 77) u80 80),(R u1 Z42 1)⟩,⟨Z1360,Z5299,Z1360,Z1360⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z5683 u100 100),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3489,(R Z6577 u95 95),Z3489,Z3489⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4969,Z7508,(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R (R Z5374 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2722,Z5785,Z2722,Z2722⟩,⟨Z3707,(R (R Z6792 u68 68) u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R Z5067 u84 84),Z7717,(R u1 Z817 1)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z5465,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2954 121),(R Z6040 u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3881,(R Z6911 u75 75),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R (R Z5197 u26 26) u90 90) u102 102),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2198,Z5586,Z2198,Z2198⟩,⟨(R u126 Z3208 126),(R Z6292 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨Z4679,(R Z7078 u80 80),Z4679,Z4679⟩⟩⟩,⟨⟨⟨Z162,(R Z4885 u76 76),(R Z7347 u77 77),Z162⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5321 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2512 57),(R Z5709 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z6654,Z3522,Z3522⟩⟩,⟨⟨Z555,(R Z4996 u100 100),Z7553,Z555⟩,⟨Z1746,(R (R Z5392 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2770,Z5833,Z2770,Z2770⟩,⟨Z3742,(R (R Z6819 u28 28) u68 68),Z3742,Z3742⟩⟩,⟨⟨Z868,(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z7753 u28 28),Z868⟩,⟨Z1948,Z5505,Z1948,Z1948⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6078,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4095,(R Z6939 u80 80),Z4095,Z4095⟩⟩,⟨⟨(R Z1102 u30 30),(R Z5223 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2253,(R Z5607 u102 102),Z2253,Z2253⟩,⟨Z3333,(R Z6333 u80 80),Z3333,Z3333⟩,⟨(R (R Z4755 u76 76) u84 84),Z7152,(R (R Z4755 u76 76) u84 84),(R (R Z4755 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4921 u26 26) u90 90),(R Z7407 u80 80),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1536 126),(R (R Z5339 u26 26) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2585,(R Z5728 u102 102),Z2585,Z2585⟩,⟨Z3593,(R (R Z6733 u68 68) u80 80),Z3593,Z3593⟩⟩,⟨⟨Z652,Z5014,(R Z7593 u28 28),Z652⟩,⟨Z1788,(R (R Z5413 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2837,Z5906,Z2837,Z2837⟩,⟨Z3787,(R (R Z6849 u68 68) u95 95),Z3787,Z3787⟩⟩,⟨⟨Z926,(R (R Z5128 u84 84) u100 100),Z7798,Z926⟩,⟨(R Z2053 u56 56),(R (R Z5533 u102 102) u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3057 121),Z6140,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R (R Z4279 u26 26) u90 90) u107 107),Z6988,(R (R (R Z4279 u26 26) u90 90) u107 107),(R (R (R Z4279 u26 26) u90 90) u107 107)⟩⟩,⟨⟨Z1127,Z5246,Z1127,Z1127⟩,⟨(R (R Z2294 u76 76) u100 100),Z5634,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3382,Z6408,Z3382,Z3382⟩,⟨(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R Z7207 u75 75),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4833 u76 76),(R (R Z7256 u28 28) u75 75),(R u65 Z23 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5273,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u62 Z2365 62),(R Z5668 u100 100),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3447,Z6512,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z401 1),Z4952,(R Z7469 u80 80),(R u1 Z401 1)⟩,⟨Z1643,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1643,Z1643⟩,⟨(R u116 Z2646 116),Z5761,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3654,(R (R Z6772 u68 68) u77 77),Z3654,Z3654⟩⟩,⟨⟨Z772,Z5041,Z7673,Z772⟩,⟨(R Z1844 u52 52),Z5442,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2939 57),(R Z6002 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,(R Z6891 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z1023,(R (R Z5164 u84 84) u107 107),Z1023,Z1023⟩,⟨Z2162,Z5564,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6232 u75 75),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R Z4527 u102 102),(R (R Z7059 u77 77) u95 95),(R Z4527 u102 102),(R Z4527 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4855 u76 76) u102 102),(R (R Z7301 u77 77) u80 80),(R u65 Z69 65)⟩,⟨Z1369,Z5306,Z1369,Z1369⟩,⟨Z2469,(R Z5688 u100 100),Z2469,Z2469⟩,⟨Z3500,(R Z6587 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R Z491 u90 90),Z4981,Z7518,(R Z491 u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5378 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2732,(R Z5798 u107 107),Z2732,Z2732⟩,⟨Z3713,(R (R Z6796 u28 28) u68 68),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z830 1),(R Z5072 u84 84),(R (R Z7733 u28 28) u95 95),(R u1 Z830 1)⟩,⟨Z1927,Z5472,Z1927,Z1927⟩,⟨(R u121 Z2958 121),Z6046,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3885,(R Z6920 u77 77),Z3885,Z3885⟩⟩,⟨⟨Z1076,(R (R Z5201 u26 26) u90 90),Z1076,Z1076⟩,⟨(R Z2214 u47 47),(R Z5590 u100 100),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3229,(R Z6304 u80 80),Z3229,Z3229⟩,⟨(R Z4734 u76 76),Z7101,(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z7366 u77 77) u95 95),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1461,(R (R Z5326 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u121 Z2538 121),(R Z5713 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,(R Z6713 u68 68),Z3534,Z3534⟩⟩,⟨⟨Z564,(R Z5001 u100 100),Z7570,Z564⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5397 u26 26) u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u62 Z2781 62),Z5845,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R Z6831 u68 68),Z3760,Z3760⟩⟩,⟨⟨Z887,(R Z5089 u84 84),(R Z7759 u28 28),Z887⟩,⟨(R u7 Z1984 7),(R Z5512 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6100,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4163 u84 84),(R Z6949 u28 28),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩,⟨⟨Z1106,Z5228,Z1106,Z1106⟩,⟨Z2257,Z5615,Z2257,Z2257⟩,⟨Z3351,Z6356,Z3351,Z3351⟩,⟨(R (R Z4764 u76 76) u84 84),(R (R Z7182 u75 75) u77 77),(R (R Z4764 u76 76) u84 84),(R (R Z4764 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4929,(R Z7419 u80 80),(R u7 Z316 7)⟩,⟨(R Z1547 u90 90),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 Z2598 116),(R Z5733 u102 102),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3608,(R Z6742 u68 68),Z3608,Z3608⟩⟩,⟨⟨Z657,Z5019,(R Z7601 u95 95),Z657⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z5419 u100 100),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R Z2848 u56 56),Z5939,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3805,(R Z6856 u68 68),Z3805,Z3805⟩⟩,⟨⟨Z941,(R (R Z5134 u84 84) u100 100),Z7823,Z941⟩,⟨Z2083,(R Z5538 u102 102),Z2083,Z2083⟩,⟨(R (R Z3092 u52 52) u64 64),Z6155,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R (R Z4291 u26 26) u90 90),(R Z6996 u28 28),(R (R Z4291 u26 26) u90 90),(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1137 7),(R Z5251 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2316 u47 47),Z5648,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3388,Z6418,Z3388,Z3388⟩,⟨(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R Z7217 u28 28) u75 75),(R (R (R Z4791 u26 26) u76 76) u90 90),(R (R (R Z4791 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z4838 u76 76) u100 100) u102 102),(R Z7274 u75 75),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1276 121),(R Z5281 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R (R Z5673 u100 100) u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3456,(R Z6542 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z4956,(R Z7479 u80 80),(R (R Z436 u75 75) u77 77)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z5365 u26 26) u90 90) u102 102),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2658,Z5769,Z2658,Z2658⟩,⟨Z3668,(R (R Z6780 u68 68) u80 80),Z3668,Z3668⟩⟩,⟨⟨Z778,Z5056,(R Z7691 u28 28),Z778⟩,⟨Z1876,(R Z5453 u100 100),Z1876,Z1876⟩,⟨(R u57 Z2945 57),(R Z6012 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3873,Z6895,Z3873,Z3873⟩⟩,⟨⟨Z1046,(R Z5176 u84 84),Z1046,Z1046⟩,⟨Z2173,Z5568,Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6248 u77 77),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨Z4559,(R Z7064 u77 77),Z4559,Z4559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4862 u76 76),(R Z7313 u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1390 u75 75) u95 95),(R (R Z5313 u26 26) u90 90),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5694 u100 100),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3506,Z6606,Z3506,Z3506⟩⟩,⟨⟨(R Z515 u15 15),Z4987,(R Z7525 u28 28),(R Z515 u15 15)⟩,⟨Z1714,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1714,Z1714⟩,⟨Z2741,(R Z5810 u107 107),Z2741,Z2741⟩,⟨Z3722,(R Z6802 u68 68),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R (R Z7737 u28 28) u95 95),(R u65 Z847 65)⟩,⟨Z1931,(R Z5479 u107 107),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6060,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z3995 u76 76),(R Z6926 u77 77),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨Z1082,(R (R Z5206 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2245,(R Z5597 u100 100),Z2245,Z2245⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6316 u80 80) u95 95),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩,⟨(R (R Z4740 u76 76) u102 102),(R (R Z7128 u28 28) u95 95),(R (R Z4740 u76 76) u102 102),(R (R Z4740 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4910 u84 84) u102 102),(R Z7379 u77 77),Z247⟩,⟨(R Z1471 u30 30),(R (R Z5330 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2548 121),(R (R Z5718 u102 102) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,(R Z6719 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R Z572 u28 28),(R Z5005 u102 102),Z7581,(R Z572 u28 28)⟩,⟨Z1765,(R (R Z5402 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u126 (R u120 Z2800 120) 126),Z5859,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3775,(R (R (R Z6839 u28 28) u68 68) u95 95),Z3775,Z3775⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5102 u84 84),(R Z7772 u95 95),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z5520,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6112 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4231,(R Z6961 u28 28),Z4231,Z4231⟩⟩,⟨⟨Z1114,(R Z5235 u100 100),Z1114,Z1114⟩,⟨Z2261,(R Z5621 u107 107),Z2261,Z2261⟩,⟨Z3357,Z6370,Z3357,Z3357⟩,⟨(R (R Z4772 u76 76) u100 100),(R (R (R Z7193 u75 75) u80 80) u95 95),(R (R Z4772 u76 76) u100 100),(R (R Z4772 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4939 u26 26) u90 90),(R (R Z7434 u28 28) u80 80),(R u7 Z337 7)⟩,⟨Z1560,(R (R Z5347 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2611,(R Z5739 u102 102),Z2611,Z2611⟩,⟨Z3613,(R (R (R Z6749 u68 68) u75 75) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R Z676 u30 30),(R Z5027 u107 107),Z7617,(R Z676 u30 30)⟩,⟨Z1820,Z5423,Z1820,Z1820⟩,⟨(R u120 Z2856 120),(R (R Z5964 u68 68) u75 75),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3824,(R Z6865 u68 68),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z5139 u84 84) u102 102) u107 107),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u57 Z2095 57),Z5544,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3105 116),(R Z6180 u75 75),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R (R Z4307 u26 26) u90 90),(R Z7005 u95 95),(R (R Z4307 u26 26) u90 90),(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1146 7),(R Z5257 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u111 Z2323 111),(R (R Z5655 u100 100) u102 102),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3422,Z6434,Z3422,Z3422⟩,⟨(R (R (R Z4795 u26 26) u76 76) u90 90),(R (R Z7228 u28 28) u75 75),(R (R (R Z4795 u26 26) u76 76) u90 90),(R (R (R Z4795 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4804 u76 76) u107 107),(R Z7244 u75 75),(R u1 Z7 1)⟩,⟨Z1193,(R Z5262 u102 102),Z1193,Z1193⟩,⟨(R u62 Z2351 62),(R (R Z5661 u100 100) u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3434,Z6468,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4944 u26 26) u90 90),(R (R Z7446 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R Z1578 u15 15),(R (R (R Z5353 u26 26) u90 90) u100 100),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2635 u52 52),(R Z5748 u102 102),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3618,(R (R (R Z6755 u68 68) u75 75) u95 95),Z3618,Z3618⟩⟩,⟨⟨(R (R Z700 u77 77) u80 80),Z5032,Z7629,(R (R Z700 u77 77) u80 80)⟩,⟨Z1829,(R Z5431 u100 100),Z1829,Z1829⟩,⟨(R u120 Z2914 120),(R Z5980 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3837,(R Z6884 u75 75),Z3837,Z3837⟩⟩,⟨⟨Z973,(R (R Z5146 u84 84) u102 102),Z973,Z973⟩,⟨(R u121 Z2126 121),Z5550,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6195 u28 28) u75 75),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R Z4379 u102 102),(R Z7047 u75 75),(R Z4379 u102 102),(R Z4379 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4843 u76 76) u100 100),(R Z7283 u75 75),(R u1 Z39 1)⟩,⟨Z1341,Z5290,Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R (R Z5679 u100 100) u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,(R Z6566 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z466 u26 26),Z4966,Z7495,(R Z466 u26 26)⟩,⟨(R u65 Z1689 65),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5781,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3691,(R (R Z6787 u68 68) u80 80),Z3691,Z3691⟩⟩,⟨⟨Z784,(R (R Z5062 u84 84) u102 102),Z7708,Z784⟩,⟨Z1897,(R Z5462 u102 102),Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z6032,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3878,(R Z6905 u75 75),Z3878,Z3878⟩⟩,⟨⟨Z1058,(R (R Z5194 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2186,Z5580,Z2186,Z2186⟩,⟨(R u126 Z3205 126),(R Z6268 u77 77),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4651,(R Z7075 u80 80),Z4651,Z4651⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4875 u76 76) u107 107),(R Z7337 u77 77),Z159⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5703 u100 100),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3517,Z6634,Z3517,Z3517⟩⟩,⟨⟨Z550,(R (R Z4993 u100 100) u107 107),(R Z7535 u95 95),Z550⟩,⟨Z1729,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1729,Z1729⟩,⟨Z2766,Z5823,Z2766,Z2766⟩,⟨Z3738,(R Z6812 u68 68),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z7748 u28 28),(R u65 Z856 65)⟩,⟨Z1945,Z5492,Z1945,Z1945⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6072,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4075 u100 100),(R Z6933 u80 80),(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩,⟨⟨(R Z1098 u30 30),(R Z5211 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2250,(R Z5603 u102 102),Z2250,Z2250⟩,⟨Z3321,(R Z6326 u80 80),Z3321,Z3321⟩,⟨(R Z4750 u76 76),(R Z7139 u95 95),(R Z4750 u76 76),(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨Z290,(R Z4917 u84 84),(R (R Z7401 u28 28) u80 80),Z290⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R Z5335 u26 26) u90 90),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R Z2581 u52 52),(R Z5725 u102 102),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3579,(R Z6727 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R Z621 u15 15),(R Z5011 u102 102),(R Z7590 u28 28),(R Z621 u15 15)⟩,⟨Z1777,(R (R Z5408 u26 26) u90 90),Z1777,Z1777⟩,⟨(R u126 Z2816 126),(R Z5894 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3783,(R (R Z6844 u28 28) u68 68),Z3783,Z3783⟩⟩,⟨⟨Z917,(R Z5125 u84 84),(R Z7782 u95 95),Z917⟩,⟨Z2041,(R Z5530 u100 100),Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z6130 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4267 u26 26) u90 90) u100 100),Z6977,(R (R (R Z4267 u26 26) u90 90) u100 100),(R (R (R Z4267 u26 26) u90 90) u100 100)⟩⟩,⟨⟨Z1124,Z5241,Z1124,Z1124⟩,⟨(R (R Z2291 u76 76) u107 107),Z5630,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3376,Z6386,Z3376,Z3376⟩,⟨(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z7203 u75 75),(R (R (R Z4784 u26 26) u76 76) u90 90),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4826 u76 76) u100 100),(R (R Z7251 u28 28) u75 75),(R u1 Z18 1)⟩,⟨(R Z1206 u56 56),(R Z5267 u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2360 62),(R Z5665 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,Z6492,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4948 u26 26) u90 90),(R (R Z7455 u80 80) u95 95),(R u1 Z389 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5357 u26 26) u90 90) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2643 116),(R Z5754 u107 107),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3642,(R (R Z6760 u68 68) u75 75),Z3642,Z3642⟩⟩,⟨⟨(R Z704 u80 80),Z5037,(R Z7654 u95 95),(R Z704 u80 80)⟩,⟨(R Z1839 u52 52),Z5435,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z5992 u28 28) u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3860,Z6888,Z3860,Z3860⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5155 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2151,Z5560,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6212 u75 75),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨Z4405,(R Z7055 u77 77),Z4405,Z4405⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R (R Z7297 u28 28) u77 77) u80 80),(R u65 Z66 65)⟩,⟨(R Z1363 u28 28),Z5301,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z5685 u100 100),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3491,(R Z6579 u95 95),Z3491,Z3491⟩⟩,⟨⟨(R Z488 u76 76),Z4978,(R Z7512 u28 28),(R Z488 u76 76)⟩,⟨(R u65 Z1698 65),(R (R Z5375 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2723,Z5788,Z2723,Z2723⟩,⟨Z3708,(R Z6793 u68 68),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z819 1),(R Z5068 u84 84),Z7719,(R u1 Z819 1)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),Z5466,(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2955 121),(R Z6041 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3882,(R Z6913 u75 75),Z3882,Z3882⟩⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5198 u26 26) u90 90),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2204,(R (R Z5587 u100 100) u102 102),Z2204,Z2204⟩,⟨(R u126 Z3209 126),(R Z6294 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4691,Z7087,Z4691,Z4691⟩⟩⟩,⟨⟨⟨Z163,(R Z4900 u76 76),(R Z7349 u77 77),Z163⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z5710 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z6672,Z3524,Z3524⟩⟩,⟨⟨Z557,(R Z4997 u100 100),Z7557,Z557⟩,⟨Z1758,(R (R Z5393 u26 26) u90 90),Z1758,Z1758⟩,⟨Z2772,Z5834,Z2772,Z2772⟩,⟨Z3756,(R Z6823 u68 68),Z3756,Z3756⟩⟩,⟨⟨Z871,(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z7754 u28 28),Z871⟩,⟨Z1949,(R Z5509 u100 100),Z1949,Z1949⟩,⟨Z3018,Z6080,Z3018,Z3018⟩,⟨Z4099,(R Z6940 u80 80),Z4099,Z4099⟩⟩,⟨⟨Z1103,(R Z5224 u102 102),Z1103,Z1103⟩,⟨Z2254,(R Z5608 u107 107),Z2254,Z2254⟩,⟨Z3337,(R Z6336 u80 80),Z3337,Z3337⟩,⟨(R (R (R Z4756 u76 76) u84 84) u100 100),Z7154,(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4925 u100 100),(R Z7412 u80 80),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u126 Z1541 126),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2586 u52 52),(R Z5730 u102 102),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3594,(R Z6735 u68 68),Z3594,Z3594⟩⟩,⟨⟨Z653,Z5015,(R Z7596 u28 28),Z653⟩,⟨Z1790,(R (R Z5414 u26 26) u90 90),Z1790,Z1790⟩,⟨Z2839,Z5910,Z2839,Z2839⟩,⟨Z3789,(R (R Z6850 u68 68) u95 95),Z3789,Z3789⟩⟩,⟨⟨Z932,(R (R (R Z5129 u84 84) u100 100) u107 107),Z7799,Z932⟩,⟨(R Z2054 u56 56),(R Z5534 u102 102),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3059 121),Z6144,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4283 u26 26) u90 90),(R Z6993 u28 28),(R (R Z4283 u26 26) u90 90),(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨Z1128,(R (R Z5247 u100 100) u102 102),Z1128,Z1128⟩,⟨Z2295,Z5636,Z2295,Z2295⟩,⟨Z3384,(R Z6410 u28 28),Z3384,Z3384⟩,⟨(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R Z7209 u75 75),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4834 u76 76),(R (R Z7259 u75 75) u95 95),(R u65 Z31 65)⟩,⟨Z1235,Z5275,Z1235,Z1235⟩,⟨(R u62 Z2367 62),(R Z5670 u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,Z6518,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z402 1),Z4953,(R Z7470 u80 80),(R u1 Z402 1)⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R (R Z5362 u26 26) u90 90) u100 100),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u116 Z2647 116),Z5766,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3656,(R (R Z6773 u68 68) u77 77),Z3656,Z3656⟩⟩,⟨⟨Z774,Z5050,(R (R Z7688 u28 28) u95 95),Z774⟩,⟨Z1871,(R (R Z5443 u100 100) u102 102),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6004 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,(R Z6892 u95 95),Z3864,Z3864⟩⟩,⟨⟨Z1024,(R Z5166 u84 84),Z1024,Z1024⟩,⟨Z2164,Z5565,Z2164,Z2164⟩,⟨(R u62 Z3181 62),(R (R Z6236 u77 77) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4531 u102 102),(R Z7061 u77 77),(R Z4531 u102 102),(R Z4531 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4857 u76 76) u102 102),(R (R Z7302 u77 77) u80 80),(R u65 Z70 65)⟩,⟨Z1376,Z5308,Z1376,Z1376⟩,⟨Z2472,(R Z5689 u100 100),Z2472,Z2472⟩,⟨Z3501,(R Z6588 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4982 u107 107),(R (R Z7522 u28 28) u95 95),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5380 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R Z5800 u107 107),Z2735,Z2735⟩,⟨Z3715,(R Z6798 u68 68),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z7734 u28 28) u95 95),(R u65 Z840 65)⟩,⟨Z1928,(R Z5474 u107 107),Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z6048,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3886,(R (R Z6922 u28 28) u77 77),Z3886,Z3886⟩⟩,⟨⟨Z1077,(R (R Z5202 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2242,(R Z5591 u100 100),Z2242,Z2242⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6308 u80 80),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,⟨(R (R (R Z4735 u26 26) u76 76) u90 90),Z7111,(R (R (R Z4735 u26 26) u76 76) u90 90),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4906 u84 84),(R Z7371 u77 77),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1464,(R (R Z5327 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u121 Z2541 121),(R Z5715 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R (R Z6715 u68 68) u77 77),Z3545,Z3545⟩⟩,⟨⟨(R Z569 u28 28),(R Z5002 u102 102),Z7572,(R Z569 u28 28)⟩,⟨(R Z1762 u100 100),(R (R Z5398 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 Z2789 62),Z5846,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3762,(R Z6832 u68 68),Z3762,Z3762⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5091 u84 84) u102 102),(R Z7765 u28 28),(R Z889 u26 26)⟩,⟨(R u7 Z1987 7),Z5513,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R Z6104 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4191 u26 26) u90 90),Z6954,(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨Z1107,Z5230,Z1107,Z1107⟩,⟨Z2258,Z5616,Z2258,Z2258⟩,⟨Z3352,Z6360,Z3352,Z3352⟩,⟨(R (R Z4766 u76 76) u84 84),(R (R Z7184 u75 75) u77 77),(R (R Z4766 u76 76) u84 84),(R (R Z4766 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z4933,(R (R Z7424 u28 28) u80 80),(R (R u7 Z317 7) u15 15)⟩,⟨Z1554,(R (R Z5344 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u116 Z2599 116),(R Z5734 u102 102),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3609,(R Z6743 u68 68),Z3609,Z3609⟩⟩,⟨⟨Z663,Z5020,Z7605,Z663⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z5420 u102 102),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,⟨Z2851,Z5950,Z2851,Z2851⟩,⟨Z3806,(R Z6858 u68 68),Z3806,Z3806⟩⟩,⟨⟨Z943,(R (R Z5136 u84 84) u100 100),Z7826,Z943⟩,⟨(R u57 Z2086 57),(R Z5540 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6168,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4295 u26 26) u90 90),(R Z6997 u28 28),(R (R Z4295 u26 26) u90 90),(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1141 7),(R Z5252 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2318 u47 47),Z5649,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3390,Z6424,Z3390,Z3390⟩,⟨(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z7221 u75 75),(R (R (R Z4792 u26 26) u76 76) u90 90),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4839 u76 76) u100 100),(R Z7277 u75 75),Z35⟩,⟨(R u121 Z1277 121),(R Z5283 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R (R Z5674 u100 100) u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3458,(R Z6550 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z440,Z4958,(R Z7485 u80 80),Z440⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z5366 u26 26) u90 90) u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2665,Z5770,Z2665,Z2665⟩,⟨Z3672,(R (R Z6782 u68 68) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R Z779 u15 15),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7693 u28 28),(R Z779 u15 15)⟩,⟨Z1879,(R Z5454 u102 102),Z1879,Z1879⟩,⟨(R u57 Z2946 57),(R Z6014 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3874,Z6896,Z3874,Z3874⟩⟩,⟨⟨Z1047,(R Z5185 u84 84),Z1047,Z1047⟩,⟨Z2175,Z5570,Z2175,Z2175⟩,⟨(R u126 Z3197 126),(R Z6252 u77 77),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4567,(R Z7068 u80 80),Z4567,Z4567⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4863 u76 76),(R Z7314 u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1392 u75 75) u95 95),(R (R Z5314 u26 26) u90 90),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R Z2480 u64 64),(R Z5696 u100 100),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3509,Z6610,Z3509,Z3509⟩⟩,⟨⟨(R Z518 u15 15),Z4989,(R Z7526 u28 28),(R Z518 u15 15)⟩,⟨Z1723,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1723,Z1723⟩,⟨Z2744,(R Z5812 u107 107),Z2744,Z2744⟩,⟨Z3724,(R Z6805 u68 68),Z3724,Z3724⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R Z7741 u28 28),(R u65 Z849 65)⟩,⟨Z1933,(R Z5480 u107 107),Z1933,Z1933⟩,⟨(R u121 Z2963 121),(R Z6062 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4059 u26 26) u90 90),(R Z6927 u77 77),(R (R Z4059 u26 26) u90 90),(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨Z1086,(R (R Z5207 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2246,(R Z5598 u102 102),Z2246,Z2246⟩,⟨(R u111 Z3254 111),(R Z6318 u80 80),(R u111 Z3254 111),(R u111 Z3254 111)⟩,⟨(R (R Z4742 u76 76) u107 107),(R Z7129 u28 28),(R (R Z4742 u76 76) u107 107),(R (R Z4742 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨Z267,(R Z4911 u84 84),(R Z7382 u77 77),Z267⟩,⟨(R Z1472 u30 30),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2550 121),(R (R Z5719 u102 102) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,(R Z6720 u68 68),Z3550,Z3550⟩⟩,⟨⟨Z605,(R Z5006 u102 102),Z7582,Z605⟩,⟨Z1767,(R (R Z5403 u26 26) u90 90),Z1767,Z1767⟩,⟨(R u126 Z2803 126),Z5865,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3776,(R (R Z6840 u28 28) u68 68),Z3776,Z3776⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5111 u84 84),(R Z7776 u95 95),(R (R Z912 u84 84) u90 90)⟩,⟨Z2030,(R (R Z5521 u100 100) u102 102),Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z6116,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4253 u26 26) u90 90),Z6965,(R (R Z4253 u26 26) u90 90),(R (R Z4253 u26 26) u90 90)⟩⟩,⟨⟨Z1118,(R Z5236 u102 102),Z1118,Z1118⟩,⟨Z2262,(R Z5623 u107 107),Z2262,Z2262⟩,⟨Z3359,Z6374,Z3359,Z3359⟩,⟨(R (R Z4773 u76 76) u102 102),(R (R Z7196 u75 75) u80 80),(R (R Z4773 u76 76) u102 102),(R (R Z4773 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z4940 u26 26) u90 90) u100 100),(R Z7438 u80 80),(R u7 Z338 7)⟩,⟨Z1564,(R (R Z5348 u26 26) u90 90),Z1564,Z1564⟩,⟨Z2613,(R Z5741 u102 102),Z2613,Z2613⟩,⟨Z3614,(R (R Z6750 u68 68) u75 75),Z3614,Z3614⟩⟩,⟨⟨(R Z677 u30 30),(R Z5028 u107 107),Z7618,(R Z677 u30 30)⟩,⟨Z1822,Z5425,Z1822,Z1822⟩,⟨Z2862,(R (R Z5968 u68 68) u77 77),Z2862,Z2862⟩,⟨Z3825,(R Z6869 u68 68),Z3825,Z3825⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5141 u84 84) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2100 57),Z5545,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z3106 116),(R Z6184 u75 75),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R Z4311 u26 26) u90 90),Z7018,(R (R Z4311 u26 26) u90 90),(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1148 7),(R Z5258 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2326,(R (R Z5656 u100 100) u102 102),Z2326,Z2326⟩,⟨Z3424,Z6448,Z3424,Z3424⟩,⟨(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z7232 u75 75),(R (R (R Z4797 u26 26) u76 76) u90 90),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4812 u76 76),(R Z7247 u75 75),(R u1 Z15 1)⟩,⟨Z1199,(R Z5263 u102 102),Z1199,Z1199⟩,⟨(R u62 Z2354 62),(R (R Z5662 u100 100) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,Z6472,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4945 u26 26) u90 90),(R (R Z7448 u28 28) u80 80),(R u7 Z343 7)⟩,⟨(R Z1579 u15 15),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2637 u52 52),(R Z5749 u102 102),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3619,(R (R Z6756 u68 68) u75 75),Z3619,Z3619⟩⟩,⟨⟨(R (R Z701 u77 77) u80 80),Z5034,Z7637,(R (R Z701 u77 77) u80 80)⟩,⟨Z1831,(R Z5432 u102 102),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z5984 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3854,(R Z6885 u77 77),Z3854,Z3854⟩⟩,⟨⟨Z976,(R (R Z5147 u84 84) u102 102),Z976,Z976⟩,⟨(R u121 Z2128 121),(R Z5555 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6196 u28 28) u75 75),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4387 u107 107),(R Z7048 u75 75),(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4847 u76 76) u100 100),(R Z7289 u75 75),(R u1 Z40 1)⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨(R u111 Z2430 111),(R Z5680 u100 100),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3473,(R Z6572 u95 95),Z3473,Z3473⟩⟩,⟨⟨Z473,(R Z4967 u100 100),Z7497,Z473⟩,⟨(R u65 Z1692 65),(R (R (R Z5372 u26 26) u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z5782,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3692,(R (R Z6788 u68 68) u80 80),Z3692,Z3692⟩⟩,⟨⟨Z811,(R Z5063 u84 84),Z7712,Z811⟩,⟨Z1914,(R Z5463 u102 102),Z1914,Z1914⟩,⟨(R u121 Z2952 121),(R Z6036 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3879,(R Z6906 u75 75),Z3879,Z3879⟩⟩,⟨⟨Z1067,(R (R Z5195 u26 26) u90 90),Z1067,Z1067⟩,⟨Z2187,Z5582,Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z6272 u77 77),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4659,(R Z7076 u80 80),Z4659,Z4659⟩⟩⟩,⟨⟨⟨Z160,(R Z4883 u76 76),(R Z7339 u77 77),Z160⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5319 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2507,(R Z5704 u100 100),Z2507,Z2507⟩,⟨Z3519,Z6638,Z3519,Z3519⟩⟩,⟨⟨Z551,(R Z4994 u100 100),Z7547,Z551⟩,⟨Z1734,(R (R Z5390 u26 26) u90 90),Z1734,Z1734⟩,⟨Z2767,Z5824,Z2767,Z2767⟩,⟨Z3739,(R Z6814 u68 68),Z3739,Z3739⟩⟩,⟨⟨Z859,(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z7749 u28 28),Z859⟩,⟨Z1946,Z5498,Z1946,Z1946⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6073,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4079 u102 102),(R (R Z6936 u28 28) u80 80),(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩,⟨⟨(R Z1100 u30 30),Z5221,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2251,(R Z5604 u102 102),Z2251,Z2251⟩,⟨Z3325,(R Z6328 u80 80),Z3325,Z3325⟩,⟨(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R Z7141 u95 95),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4919 u84 84),(R Z7403 u80 80),(R (R Z294 u69 69) u72 72)⟩,⟨(R u126 Z1530 126),(R (R Z5336 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2582 u52 52),(R Z5726 u102 102),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3589,(R (R Z6731 u68 68) u75 75),Z3589,Z3589⟩⟩,⟨⟨(R Z623 u15 15),(R Z5012 u107 107),(R Z7591 u28 28),(R Z623 u15 15)⟩,⟨Z1779,(R (R Z5410 u26 26) u90 90),Z1779,Z1779⟩,⟨Z2825,Z5898,Z2825,Z2825⟩,⟨Z3784,(R (R Z6847 u28 28) u68 68),Z3784,Z3784⟩⟩,⟨⟨Z921,(R Z5126 u84 84),(R Z7787 u95 95),Z921⟩,⟨Z2043,(R Z5531 u100 100),Z2043,Z2043⟩,⟨(R u121 Z3048 121),(R Z6136 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4271 u26 26) u90 90) u102 102),Z6978,(R (R (R Z4271 u26 26) u90 90) u102 102),(R (R (R Z4271 u26 26) u90 90) u102 102)⟩⟩,⟨⟨Z1125,Z5242,Z1125,Z1125⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5631,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3378,Z6400,Z3378,Z3378⟩,⟨(R (R (R Z4785 u26 26) u76 76) u90 90),(R Z7204 u75 75),(R (R (R Z4785 u26 26) u76 76) u90 90),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4827 u76 76) u102 102),(R (R Z7252 u28 28) u75 75),(R u65 Z21 65)⟩,⟨(R Z1207 u56 56),(R Z5268 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2362 62),(R Z5666 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,(R Z6500 u95 95),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4950 u26 26) u90 90),(R (R Z7457 u80 80) u95 95),(R u1 Z392 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5358 u26 26) u90 90) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),(R Z5757 u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3645,(R (R (R Z6764 u68 68) u77 77) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z770,Z5038,(R Z7656 u95 95),Z770⟩,⟨(R Z1842 u52 52),Z5438,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z5996 u68 68) u95 95),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3861,Z6889,Z3861,Z3861⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5156 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2157,Z5561,Z2157,Z2157⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6216 u75 75),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,⟨(R Z4483 u100 100),(R Z7057 u77 77),(R Z4483 u100 100),(R Z4483 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4852 u76 76) u102 102),(R (R (R Z7298 u77 77) u80 80) u95 95),(R u65 Z67 65)⟩,⟨(R Z1364 u28 28),Z5302,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 (R (R Z2448 u103 103) u107 107) 111),(R Z5686 u100 100),(R u111 (R (R Z2448 u103 103) u107 107) 111),(R u111 (R (R Z2448 u103 103) u107 107) 111)⟩,⟨Z3495,(R Z6580 u95 95),Z3495,Z3495⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4979 u100 100),Z7514,(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5376 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2729,(R Z5790 u107 107),Z2729,Z2729⟩,⟨Z3710,(R Z6794 u68 68),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),(R Z5069 u84 84),Z7723,(R u1 Z823 1)⟩,⟨(R (R Z1923 u69 69) u103 103),Z5468,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2956 121),(R Z6042 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3883,(R Z6918 u77 77),Z3883,Z3883⟩⟩,⟨⟨(R Z1074 u69 69),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z2210 u47 47),(R Z5588 u100 100),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6296 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,⟨Z4719,Z7091,Z4719,Z4719⟩⟩⟩,⟨⟨⟨Z164,(R Z4903 u76 76),(R (R Z7358 u28 28) u77 77),Z164⟩,⟨Z1447,(R (R Z5323 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u57 Z2521 57),(R Z5711 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,Z6686,Z3528,Z3528⟩⟩,⟨⟨Z559,(R Z4998 u100 100),Z7563,Z559⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5395 u26 26) u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u62 Z2777 62),Z5837,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3758,(R Z6825 u68 68),Z3758,Z3758⟩⟩,⟨⟨Z877,(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z7755 u28 28),Z877⟩,⟨Z1950,(R Z5510 u102 102),Z1950,Z1950⟩,⟨(R u57 Z3019 57),Z6082,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4107,(R Z6941 u80 80),Z4107,Z4107⟩⟩,⟨⟨Z1104,(R Z5226 u107 107),Z1104,Z1104⟩,⟨Z2255,Z5610,Z2255,Z2255⟩,⟨Z3339,(R Z6348 u80 80),Z3339,Z3339⟩,⟨(R (R (R Z4759 u76 76) u84 84) u107 107),Z7159,(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R (R Z4759 u76 76) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4926 u102 102),(R (R Z7413 u28 28) u80 80),(R (R Z298 u69 69) u102 102)⟩,⟨(R u126 Z1542 126),(R (R (R Z5341 u26 26) u90 90) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2589 116),(R Z5731 u102 102),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3595,(R (R Z6738 u28 28) u68 68),Z3595,Z3595⟩⟩,⟨⟨Z654,Z5016,(R Z7597 u95 95),Z654⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R Z5417 u26 26) u90 90),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨Z2842,Z5930,Z2842,Z2842⟩,⟨Z3801,(R (R Z6851 u68 68) u95 95),Z3801,Z3801⟩⟩,⟨⟨Z938,(R (R Z5131 u84 84) u100 100),Z7808,Z938⟩,⟨(R Z2055 u56 56),(R Z5536 u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3069 u107 107),Z6148,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4285 u26 26) u90 90),(R Z6994 u28 28),(R (R Z4285 u26 26) u90 90),(R (R Z4285 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1132 7),(R Z5248 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2304,Z5639,Z2304,Z2304⟩,⟨Z3385,(R Z6412 u28 28),Z3385,Z3385⟩,⟨(R (R (R Z4789 u26 26) u76 76) u90 90),(R Z7211 u75 75),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4836 u76 76),(R (R Z7261 u75 75) u95 95),(R u65 Z32 65)⟩,⟨(R u57 Z1248 57),Z5276,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2368 62),(R Z5671 u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,Z6532,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z421 65),(R Z4954 u100 100),(R Z7473 u80 80),(R u65 Z421 65)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z5363 u26 26) u90 90) u102 102),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R u116 Z2648 116),Z5767,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3658,(R (R Z6775 u68 68) u77 77),Z3658,Z3658⟩⟩,⟨⟨Z775,Z5052,(R Z7689 u28 28),Z775⟩,⟨Z1873,(R Z5447 u100 100),Z1873,Z1873⟩,⟨(R u57 Z2942 57),(R Z6008 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3866,Z6893,Z3866,Z3866⟩⟩,⟨⟨Z1032,(R Z5170 u84 84),Z1032,Z1032⟩,⟨Z2166,Z5566,Z2166,Z2166⟩,⟨(R u62 Z3182 62),(R Z6240 u77 77),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R Z4539 u102 102),(R Z7062 u77 77),(R Z4539 u102 102),(R Z4539 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4859 u76 76) u107 107),(R (R Z7303 u77 77) u80 80),(R u65 Z71 65)⟩,⟨(R (R Z1388 u75 75) u95 95),Z5309,(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5691 u100 100),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3503,(R Z6600 u95 95),Z3503,Z3503⟩⟩,⟨⟨Z503,Z4984,(R Z7523 u28 28),Z503⟩,⟨Z1706,(R (R Z5381 u26 26) u90 90),Z1706,Z1706⟩,⟨Z2738,(R Z5801 u107 107),Z2738,Z2738⟩,⟨Z3716,(R Z6799 u68 68),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z7735 u28 28) u95 95),(R u65 Z843 65)⟩,⟨Z1929,(R Z5475 u107 107),Z1929,Z1929⟩,⟨(R u121 Z2960 121),Z6052,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3979 u76 76) u84 84),(R (R Z6923 u77 77) u95 95),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨Z1079,(R (R Z5203 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2243,(R Z5593 u100 100),Z2243,Z2243⟩,⟨(R Z3233 u64 64),(R (R Z6310 u28 28) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨(R Z4736 u76 76),Z7114,(R Z4736 u76 76),(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4908 u84 84),(R Z7373 u77 77),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1469 u30 30),(R (R (R Z5328 u26 26) u90 90) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2542 121),(R Z5716 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R (R Z6716 u68 68) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z5003 u102 102) u107 107),Z7574,(R Z570 u28 28)⟩,⟨(R Z1763 u102 102),(R (R Z5399 u26 26) u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),Z5849,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,(R Z6833 u68 68),Z3763,Z3763⟩⟩,⟨⟨Z897,(R Z5097 u84 84),(R Z7769 u95 95),Z897⟩,⟨(R u7 Z1990 7),Z5516,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z6107 u77 77),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4223,Z6955,Z4223,Z4223⟩⟩,⟨⟨Z1108,Z5231,Z1108,Z1108⟩,⟨Z2259,(R Z5617 u107 107),Z2259,Z2259⟩,⟨Z3353,(R Z6362 u28 28),Z3353,Z3353⟩,⟨(R (R Z4767 u76 76) u84 84),(R (R Z7188 u75 75) u80 80),(R (R Z4767 u76 76) u84 84),(R (R Z4767 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4937 u26 26) u90 90),(R Z7428 u80 80),(R u7 Z335 7)⟩,⟨Z1555,(R (R Z5345 u26 26) u90 90),Z1555,Z1555⟩,⟨(R u116 Z2602 116),(R Z5736 u102 102),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3610,(R Z6744 u68 68),Z3610,Z3610⟩⟩,⟨⟨Z665,(R Z5021 u107 107),Z7608,Z665⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5421,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u120 Z2852 120),(R Z5956 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3821,(R Z6859 u68 68),Z3821,Z3821⟩⟩,⟨⟨Z958,(R (R Z5137 u84 84) u100 100),Z7829,Z958⟩,⟨(R u57 Z2089 57),(R Z5541 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6172 u75 75) u77 77),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4297 u26 26) u90 90),(R Z7003 u95 95),(R (R Z4297 u26 26) u90 90),(R (R Z4297 u26 26) u90 90)⟩⟩,⟨⟨(R u7 Z1143 7),(R Z5254 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2319 u47 47),(R (R Z5653 u100 100) u102 102),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3413,Z6428,Z3413,Z3413⟩,⟨(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z7223 u75 75),(R (R (R Z4793 u26 26) u76 76) u90 90),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7278 u75 75),(R u1 Z36 1)⟩,⟨(R u121 Z1279 121),(R Z5284 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2384 126),(R (R Z5675 u100 100) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z6551 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z453,Z4959,Z7489,Z453⟩,⟨Z1659,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5772,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3675,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3675,Z3675⟩⟩,⟨⟨(R Z780 u15 15),(R Z5058 u84 84),(R Z7699 u95 95),(R Z780 u15 15)⟩,⟨Z1885,(R (R Z5455 u102 102) u107 107),Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R Z6016 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3875,Z6897,Z3875,Z3875⟩⟩,⟨⟨Z1049,(R Z5188 u84 84),Z1049,Z1049⟩,⟨Z2177,Z5571,Z2177,Z2177⟩,⟨(R u126 Z3198 126),(R (R Z6254 u28 28) u77 77),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4575,(R Z7069 u80 80),Z4575,Z4575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4866 u76 76),(R Z7316 u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1393 u75 75) u95 95),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R u111 Z2481 111),(R Z5698 u100 100),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3510,Z6614,Z3510,Z3510⟩⟩,⟨⟨(R Z519 u15 15),Z4990,(R Z7527 u28 28),(R Z519 u15 15)⟩,⟨Z1724,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1724,Z1724⟩,⟨Z2745,(R Z5816 u107 107),Z2745,Z2745⟩,⟨Z3733,(R (R Z6808 u28 28) u68 68),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z7742 u28 28),(R u65 Z851 65)⟩,⟨Z1934,Z5482,Z1934,Z1934⟩,⟨(R u121 Z2964 121),(R Z6063 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4067,(R Z6928 u77 77),Z4067,Z4067⟩⟩,⟨⟨Z1088,Z5208,Z1088,Z1088⟩,⟨Z2247,(R (R Z5599 u102 102) u107 107),Z2247,Z2247⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6320 u80 80),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩,⟨(R Z4743 u76 76),(R Z7130 u28 28),(R Z4743 u76 76),(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4912 u84 84) u107 107),(R Z7383 u77 77),Z268⟩,⟨(R (R Z1496 u77 77) u95 95),(R (R Z5332 u26 26) u90 90),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R u121 Z2551 121),(R (R Z5721 u102 102) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,(R (R Z6721 u28 28) u68 68),Z3572,Z3572⟩⟩,⟨⟨Z606,(R Z5007 u102 102),Z7584,Z606⟩,⟨Z1770,(R (R Z5404 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u126 Z2807 126),Z5868,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3778,(R (R Z6841 u28 28) u68 68),Z3778,Z3778⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5114 u84 84),(R Z7777 u95 95),(R (R Z914 u84 84) u90 90)⟩,⟨Z2031,(R Z5522 u100 100),Z2031,Z2031⟩,⟨(R u57 Z3033 57),Z6120,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4255 u26 26) u90 90),Z6966,(R (R Z4255 u26 26) u90 90),(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨Z1119,(R Z5238 u107 107),Z1119,Z1119⟩,⟨Z2280,(R Z5624 u107 107),Z2280,Z2280⟩,⟨Z3372,Z6376,Z3372,Z3372⟩,⟨(R (R Z4775 u76 76) u107 107),(R (R Z7198 u75 75) u80 80),(R (R Z4775 u76 76) u107 107),(R (R Z4775 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R (R Z4941 u26 26) u90 90) u102 102),(R Z7440 u80 80),(R u7 Z339 7)⟩,⟨Z1566,(R (R Z5350 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2625,(R Z5742 u102 102),Z2625,Z2625⟩,⟨Z3615,(R (R Z6751 u68 68) u75 75),Z3615,Z3615⟩⟩,⟨⟨Z695,Z5029,Z7619,Z695⟩,⟨Z1823,Z5426,Z1823,Z1823⟩,⟨(R (R Z2877 u87 87) u103 103),(R (R Z5972 u68 68) u80 80),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3830,(R Z6870 u68 68),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5142 u84 84) u102 102),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z5546,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3117 116),(R Z6188 u75 75),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R Z4327 u102 102),(R (R Z7038 u75 75) u80 80),(R Z4327 u102 102),(R Z4327 u102 102)⟩⟩,⟨⟨(R u7 Z1149 7),(R (R Z5259 u102 102) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 Z2332 111),(R (R Z5657 u100 100) u102 102),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3425,Z6452,Z3425,Z3425⟩,⟨(R (R (R Z4798 u26 26) u76 76) u90 90),(R Z7234 u75 75),(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R (R Z4798 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33567 ok33567)
