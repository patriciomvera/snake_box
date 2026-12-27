import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19452 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119852807700520) (lf 286725) (lf 286725)) (node (lf 100067571941522) (lf 1130494776001740822) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709958095064) (lf 8781623064364780814404) (lf 123709958095064) (lf 123709958095064)) (lf 3473785)) (node (node (lf 112710479093893) (lf 1008906378532012084) (lf 112710479093893) (lf 112710479093893)) (node (lf 14161584323) (lf 630578716770140168) (lf 14161584323) (lf 14161584323)) (lf 139654084812974) (lf 1117019160754192486)) (node (node (lf 2214830093) (lf 918834384642457654) (lf 2214830093) (lf 2214830093)) (node (lf 15906480269) (lf 7305604284502109274124) (lf 15906480269) (lf 15906480269)) (lf 2089211) (lf 16107044936)) (node (node (lf 1400875) (lf 1080987063388209224) (lf 1400875) (lf 1400875)) (node (lf 48934106603593) (lf 8191246163922941165590) (lf 48934106603593) (lf 48934106603593)) (lf 3342663) (lf 819740898920677404))) (node (node (node (lf 1335443) (lf 981879282806980652) (lf 1335443) (lf 1335443)) (node (lf 135801968320663) (lf 1130512368456482842) (lf 135801968320663) (lf 135801968320663)) (lf 15906676933) (lf 1105992)) (node (node (lf 11879456905) (lf 139646432919604) (lf 11879456905) (lf 11879456905)) (node (lf 125908377247941) (lf 828744803935240200) (lf 125908377247941) (lf 125908377247941)) (lf 974947) (lf 475176)) (node (node (lf 778267) (lf 105557948629050) (lf 778267) (lf 778267)) (node (lf 14698586323) (lf 7231799298206673846292) (lf 14698586323) (lf 14698586323)) (lf 1148555360443678910) (lf 136353804124246)) (node (node (lf 3288703013) (lf 1117010363385987158) (lf 3288703013) (lf 3288703013)) (node (lf 136354476007636) (lf 108863999754272) (lf 136354476007636) (lf 136354476007636)) (lf 3424597) (lf 1144000075715264540))) (node (node (node (lf 10000375941) (lf 1026915279751823404) (lf 10000375941) (lf 10000375941)) (node (lf 532533) (lf 1130500274633703462) (lf 532533) (lf 532533)) (lf 16711999717) (lf 1035913685531148316)) (node (node (lf 46732801187861) (lf 131948912115764) (lf 46732801187861) (lf 46732801187861)) (node (lf 117661100425350) (lf 7305658325498614562824) (lf 117661100425350) (lf 117661100425350)) (lf 1728691) (lf 589876)) (node (node (lf 15235113123) (lf 1008922871206674490) (lf 15235113123) (lf 15235113123)) (node (lf 121510599237829) (lf 7305658332095684329492) (lf 121510599237829) (lf 121510599237829)) (lf 3326217) (lf 85765799608348)) (node (node (lf 16040468655) (lf 1130488177992351752) (lf 16040468655) (lf 16040468655)) (node (lf 14832853197) (lf 8781623046772594769956) (lf 14832853197) (lf 14832853197)) (lf 3490145) (lf 7896161312436369653788))) (node (node (node (lf 79174032212100) (lf 8265060173910305767468) (lf 79174032212100) (lf 79174032212100)) (node (lf 139650796011694) (lf 134703329247300) (lf 139650796011694) (lf 139650796011694)) (lf 15906676941) (lf 136348502523956)) (node (node (lf 6107144219) (lf 1144030862041055284) (lf 6107144219) (lf 6107144219)) (node (lf 112163810721930) (lf 6051198665889813790732) (lf 112163810721930) (lf 112163810721930)) (lf 16712130791) (lf 14227767354)) (node (node (lf 1368103) (lf 963875879145504832) (lf 1368103) (lf 1368103)) (node (lf 122610110881991) (lf 101165136347158) (lf 122610110881991) (lf 122610110881991)) (lf 3195179) (lf 9371720694350722990108)) (node (node (lf 132503030849709) (lf 1130525561388253192) (lf 132503030849709) (lf 132503030849709)) (node (lf 140202833862871) (lf 972878685991010346) (lf 140202833862871) (lf 140202833862871)) (lf 3309935) (lf 94561892663336)))) (node (node (node (node (lf 1161964990027153412) (lf 139646432919592) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 34638307581975) (lf 1103490770423824406) (lf 34638307581975) (lf 34638307581975)) (lf 7181492323) (lf 3416479)) (node (node (lf 7527046280383705464964) (lf 1144014369366392884) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15235342531) (lf 5534689829625983565832) (lf 15235342531) (lf 15235342531)) (lf 202317723713584) (lf 94568469331996)) (node (node (lf 121506572181645) (lf 1035927976698921014) (lf 121506572181645) (lf 121506572181645)) (node (lf 15101173905) (lf 891789696731185164) (lf 15101173905) (lf 15101173905)) (lf 2007277) (lf 136353133035596)) (node (node (lf 1342130966965354539) (lf 1144050653250650184) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 66526426882121) (lf 882790193923620890) (lf 66526426882121) (lf 66526426882121)) (lf 3162443) (lf 8264961085922410414108))) (node (node (node (lf 872488965) (lf 94565113954348) (lf 872488965) (lf 872488965)) (node (lf 9076653868811560468630) (lf 137999849668640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808136231) (lf 14362402902)) (node (node (lf 1543675923) (lf 981890277923356724) (lf 1543675923) (lf 1543675923)) (node (lf 954875284410613892) (lf 8191029983444245594120) (lf 954875284410613892) (lf 954875284410613892)) (lf 1666396739890462770) (lf 11543150636)) (node (node (lf 6509830173) (lf 1008911876090232890) (lf 6509830173) (lf 6509830173)) (node (lf 14430134467) (lf 828747003763834900) (lf 14430134467) (lf 14430134467)) (lf 3187075) (lf 139652607492186)) (node (node (lf 97318390292621) (lf 9371981937213971415130) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558297154224275482) (lf 891820483057057824) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3424599) (lf 981870486714122268))) (node (node (node (lf 13221666949) (lf 1116987273641410604) (lf 13221666949) (lf 13221666949)) (node (lf 434205) (lf 1130514568285077542) (lf 434205) (lf 434205)) (lf 16644882660) (lf 9328721960)) (node (node (lf 117108525670533) (lf 963882476215304244) (lf 117108525670533) (lf 117108525670533)) (node (lf 40136939708425) (lf 7305703361494888349704) (lf 40136939708425) (lf 40136939708425)) (lf 2007253) (lf 14630469684)) (node (node (lf 55528357437477) (lf 119853881704506) (lf 55528357437477) (lf 55528357437477)) (node (lf 9003002018649834406084) (lf 7305703368091958116372) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293453) (lf 981870486713860124)) (node (node (lf 12819226791) (lf 1130496974085505032) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 855785095410728998) (lf 15101304989) (lf 15101304989)) (lf 3424613) (lf 9150539909450900865052))) (node (node (node (lf 1155211) (lf 8043744281021662281772) (lf 1155211) (lf 1155211)) (node (lf 35738356162593) (lf 138003206307928) (lf 35738356162593) (lf 35738356162593)) (lf 62129856929895) (lf 105562176553024)) (node (node (lf 85772310036618) (lf 1035947767908483124) (lf 85772310036618) (lf 85772310036618)) (node (lf 42336231399437) (lf 828743704692031500) (lf 42336231399437) (lf 42336231399437)) (lf 17114783959) (lf 15301640250)) (node (node (lf 1324114369164140578) (lf 9150539929242110165056) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 122609976631447) (lf 7969732112650693017622) (lf 122609976631447) (lf 122609976631447)) (lf 3178801) (lf 85766739230748)) (node (node (lf 132503030833297) (lf 1130488178260787212) (lf 132503030833297) (lf 132503030833297)) (node (lf 139653010940122) (lf 7453376415266868084784) (lf 139653010940122) (lf 139653010940122)) (lf 3441009) (lf 1144008871808172072)))) (node (node (node (node (lf 1335429) (lf 1144034160575987752) (lf 1335429) (lf 1335429)) (node (lf 101717107957911) (lf 137999044313114) (lf 101717107957911) (lf 101717107957911)) (lf 15504007363) (lf 3441023)) (node (node (lf 1187975) (lf 116553870164020) (lf 1187975) (lf 1187975)) (node (lf 55530236715075) (lf 7305577260705321746440) (lf 55530236715075) (lf 55530236715075)) (lf 16175194349) (lf 112160655638556)) (node (node (lf 990878240020267148) (lf 8486367065097252634678) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15034056848) (lf 7969759128750899150860) (lf 15034056848) (lf 15034056848)) (lf 69826438225983) (lf 126458065109076)) (node (node (lf 94569476931722) (lf 9150593979034708475980) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526963769417) (lf 891802890870751264) (lf 66526963769417) (lf 66526963769417)) (lf 3342667) (lf 864776894657544220))) (node (node (node (lf 1409392645) (lf 819749694074175532) (lf 1409392645) (lf 1409392645)) (node (lf 16644513974) (lf 138001997414432) (lf 16644513974) (lf 16644513974)) (lf 15504007367) (lf 15301927012)) (node (node (lf 10403094675) (lf 1116998268757737524) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 891787497707929608) (lf 1630279) (lf 1630279)) (lf 2023651) (lf 116559775957036)) (node (node (lf 2886000675) (lf 1144019866924613690) (lf 2886000675) (lf 2886000675)) (node (lf 48933972254741) (lf 8191048004439824875540) (lf 48933972254741) (lf 48933972254741)) (lf 3482023) (lf 139653278580836)) (node (node (lf 792728653582860428) (lf 1117015860944126048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245001371) (lf 972886377069330464) (lf 122610245001371) (lf 122610245001371)) (lf 3440987) (lf 1080949679992668188))) (node (node (node (lf 1237127) (lf 8043645201829859950636) (lf 1237127) (lf 1237127)) (node (lf 69823350956087) (lf 138001058709546) (lf 69823350956087) (lf 69823350956087)) (lf 1630363545429098570) (lf 9329000488)) (node (node (lf 116558232961156) (lf 1080976068271767604) (lf 116558232961156) (lf 116558232961156)) (node (lf 1477229061188648968) (lf 8191237149027105013768) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 8121147447) (lf 868404)) (node (node (lf 125905692565667) (lf 123152416636986) (lf 125905692565667) (lf 125905692565667)) (node (lf 1761367) (lf 7969876226739257507860) (lf 1761367) (lf 1761367)) (lf 3195173) (lf 774704901707366428)) (node (node (lf 1450033) (lf 1103489669972656136) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 972878685722574886) (lf 1826911) (lf 1826911)) (lf 3424615) (lf 8855419025868775440412))) (node (node (node (lf 1155085) (lf 9150566939844758159404) (lf 1155085) (lf 1155085)) (node (lf 12953567408) (lf 1103500669115629636) (lf 12953567408) (lf 12953567408)) (lf 1648379043718709350) (lf 981902375571374166)) (node (node (lf 1286173) (lf 1080987063388209204) (lf 1286173) (lf 1286173)) (node (lf 13758980293) (lf 7453151215494289850380) (lf 13758980293) (lf 13758980293)) (lf 16577650871) (lf 16643981370)) (node (node (lf 819750800901554310) (lf 9150593972437638709312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9076798002144061571270) (lf 882806692101259286) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391797) (lf 981870486713958428)) (node (node (lf 1080961229026328720) (lf 1103490769752735756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 193520556818520) (lf 999907981276201030) (lf 193520556818520) (lf 193520556818520)) (lf 3359091) (lf 112155286732840)))) (node (node (node (node (lf 1597575) (lf 94562832252972) (lf 1597575) (lf 1597575)) (node (lf 101717107859607) (lf 1130500273828397082) (lf 101717107859607) (lf 101717107859607)) (lf 195719848542244) (lf 1105972)) (node (node (lf 95667176423558) (lf 126450682773556) (lf 95667176423558) (lf 95667176423558)) (node (lf 55530236715013) (lf 675614713043927048) (lf 55530236715013) (lf 55530236715013)) (lf 1974509) (lf 136349911810076)) (node (node (lf 516129) (lf 1116992771199664182) (lf 516129) (lf 516129)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (lf 140204310388927) (lf 139652204838996)) (node (node (lf 3288703019) (lf 9150593983432754987092) (lf 3288703019) (lf 3288703019)) (node (lf 136904298930391) (lf 891806189405683744) (lf 136904298930391) (lf 136904298930391)) (lf 3457357) (lf 1008892084880883740))) (node (node (node (lf 9463472261) (lf 918828887084318764) (lf 9463472261) (lf 9463472261)) (node (lf 532539) (lf 1130496975964553252) (lf 532539) (lf 532539)) (lf 16577781959) (lf 17046757502)) (node (node (lf 14161207443) (lf 117653516124212) (lf 14161207443) (lf 14161207443)) (node (lf 1468229558448218178) (lf 828752500516749320) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 2056403) (lf 125355869110316)) (node (node (lf 15235063971) (lf 136347495497786) (lf 15235063971) (lf 15235063971)) (node (lf 1531272257522401300) (lf 999880487445200916) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211529) (lf 139654620758136)) (node (node (lf 1062946280693858444) (lf 1103463281693196296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9224362949183415074970) (lf 828759099465662500) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375457) (lf 8043699236229295472668))) (node (node (node (lf 145140366778372) (lf 9150449846254446313516) (lf 145140366778372) (lf 145140366778372)) (node (lf 140200686117039) (lf 1130507971886301232) (lf 140200686117039) (lf 140200686117039)) (lf 13355938164155175485482) (lf 94567060275244)) (node (node (lf 100065692762246) (lf 1008922871206674484) (lf 100065692762246) (lf 100065692762246)) (node (lf 1486246156249423938) (lf 8191327221019652587528) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 7986798679) (lf 12214288438)) (node (node (lf 1026915284114751620) (lf 1117019159478976570) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232641372183) (lf 8191264177221939052564) (lf 52232641372183) (lf 52232641372183)) (lf 3227943) (lf 8043555121041219354652)) (node (node (lf 1369155862660481064) (lf 1130514566271811592) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 8523620447) (lf 7969876236634862157862) (lf 8523620447) (lf 8523620447)) (lf 3457387) (lf 9371981903129110954012))) (node (node (node (lf 1207006484530044932) (lf 100060390408244) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 5033730115) (lf 1130522267282505802) (lf 5033730115) (lf 5033730115)) (lf 132507192058031) (lf 1035947770391609434)) (node (node (lf 15944730714125) (lf 1144040757645852724) (lf 15944730714125) (lf 15944730714125)) (node (lf 14832738501) (lf 828744804203675660) (lf 14832738501) (lf 14832738501)) (lf 206716307161176) (lf 14362001480)) (node (node (lf 26940786663461) (lf 1008922871206674504) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076798002144061472918) (lf 7305793441184017317910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195205) (lf 1080949679992504348)) (node (node (lf 3959857203) (lf 1103489670777962516) (lf 3959857203) (lf 3959857203)) (node (lf 193520556769312) (lf 1071975470918910040) (lf 193520556769312) (lf 193520556769312)) (lf 3375481) (lf 131948911951912))))) (node (node (node (node (node (lf 548869) (lf 126450682773544) (lf 548869) (lf 548869)) (node (lf 3557072917) (lf 1130496975025029142) (lf 3557072917) (lf 3557072917)) (node (lf 1859683) (lf 8191264204709729747014) (lf 1859683) (lf 1859683)) (lf 3506553)) (node (node (lf 112711552966797) (lf 1035927976698888244) (lf 112711552966797) (lf 112711552966797)) (node (lf 15235326147) (lf 7231754255613330292744) (lf 15235326147) (lf 15235326147)) (lf 139654017630382) (lf 136348770959466)) (node (node (lf 1946329101) (lf 954863182198292534) (lf 1946329101) (lf 1946329101)) (node (lf 121509793800333) (lf 8781343810401557757964) (lf 121509793800333) (lf 121509793800333)) (lf 2056411) (lf 16643981384)) (node (node (lf 58827831877675) (lf 1117015860944044104) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526426882133) (lf 8781623039076013375510) (lf 66526426882133) (lf 66526426882133)) (lf 3424585) (lf 7527091322972686172188))) (node (node (node (lf 1597587) (lf 1008900880973856812) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 1130514567479771162) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369543845) (lf 1138760)) (node (node (lf 1187977) (lf 105557948629044) (lf 1187977) (lf 1187977)) (node (lf 117111747289221) (lf 7231799291609604079624) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 589864)) (node (node (lf 516119) (lf 918839882200645690) (lf 516119) (lf 516119)) (node (lf 14295916739) (lf 7305586274501646270484) (lf 14295916739) (lf 14295916739)) (lf 1148555360443547838) (lf 139652339056726)) (node (node (lf 26941055082509) (lf 9150593986731289870426) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 118759604551712) (lf 1794139) (lf 1794139)) (lf 3473749) (lf 918820090991411228))) (node (node (node (lf 11074117765) (lf 1035922479140782124) (lf 11074117765) (lf 11074117765)) (node (lf 532525) (lf 134702523793446) (lf 532525) (lf 532525)) (lf 16712081639) (lf 85771235967004)) (node (node (lf 10182836931262867980292) (lf 136347495497780) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 126457193447558) (lf 7969741112153366380552) (lf 126457193447558) (lf 126457193447558)) (lf 9224480056518695862450) (lf 13690830900)) (node (node (lf 8338730055520019054755) (lf 1117009263874179130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510599237781) (lf 7969741118750436147220) (lf 121510599237781) (lf 121510599237781)) (lf 3178765) (lf 85766739132444)) (node (node (lf 11745452199) (lf 137997836353544) (lf 11745452199) (lf 11745452199)) (node (lf 14832853149) (lf 828755801064947750) (lf 14832853149) (lf 14832853149)) (lf 3514795) (lf 8043735265026314502172))) (node (node (node (lf 9195012228) (lf 9150503889449974857772) (lf 9195012228) (lf 9195012228)) (node (lf 1581121) (lf 138001998348358) (lf 1581121) (lf 1581121)) (lf 15906676909) (lf 963870384875814966)) (node (node (lf 50031738724379) (lf 1117010363385823284) (lf 50031738724379) (lf 50031738724379)) (node (lf 119860459298954) (lf 6124985642184786214924) (lf 119860459298954) (lf 119860459298954)) (lf 16712130775) (lf 14362001466)) (node (node (lf 56628540153895) (lf 1008911876090298432) (lf 56628540153895) (lf 56628540153895)) (node (lf 122610110881943) (lf 882787994900365334) (lf 122610110881943) (lf 122610110881943)) (lf 3244331) (lf 819740897712701468)) (node (node (lf 132504104607919) (lf 1130534357481406472) (lf 132504104607919) (lf 132504104607919)) (node (lf 140202699612375) (lf 882806693846089776) (lf 140202699612375) (lf 140202699612375)) (lf 3342703) (lf 94562832187432)))) (node (node (node (node (lf 1106053) (lf 7114129448) (lf 1106053) (lf 1106053)) (node (lf 11437512784544503578662) (lf 1130514567211335702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504023779) (lf 3359103)) (node (node (lf 7527046286980976582794) (lf 105557411708980) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15235375299) (lf 5682263782215928414216) (lf 15235375299) (lf 15235375299)) (lf 202317723713584) (lf 10469408796)) (node (node (lf 86321998758028) (lf 100062672142390) (lf 86321998758028) (lf 86321998758028)) (node (lf 16174915729) (lf 999876089398689804) (lf 16174915729) (lf 16174915729)) (lf 1941725) (lf 139651667968076)) (node (node (lf 1342130966965346338) (lf 8855392030659290234956) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 53332287332425) (lf 891797393312579610) (lf 53332287332425) (lf 53332287332425)) (lf 3195211) (lf 8486322014807327686684))) (node (node (node (lf 1409359877) (lf 1080958476085526572) (lf 1409359877) (lf 1409359877)) (node (lf 136902151184567) (lf 138000118136864) (lf 136902151184567) (lf 136902151184567)) (lf 13208400242012121219142) (lf 14630838362)) (node (node (lf 1812111379) (lf 1008911876090232884) (lf 1812111379) (lf 1812111379)) (node (lf 1026932878448541828) (lf 693629111553441800) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023669) (lf 11543199788)) (node (node (lf 1335331) (lf 1035933474257109050) (lf 1335331) (lf 1335331)) (node (lf 14698569923) (lf 7231817312605183361044) (lf 14698569923) (lf 14698569923)) (lf 3195139) (lf 15033253984)) (node (node (lf 95119232770189) (lf 1117012562409242714) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224209946) (lf 972885277557686304) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277145) (lf 1008892084880998428))) (node (node (node (lf 13221798021) (lf 1144008871808286764) (lf 13221798021) (lf 13221798021)) (node (lf 368669) (lf 1103500667102363686) (lf 368669) (lf 368669)) (lf 16644964582) (lf 116557292929064)) (node (node (lf 85771907383428) (lf 981896874993221684) (lf 85771907383428) (lf 85771907383428)) (node (lf 48933166964745) (lf 7969786148149640167432) (lf 48933166964745) (lf 48933166964745)) (lf 8523817079) (lf 15033172020)) (node (node (lf 55528894308389) (lf 1117012562409111610) (lf 55528894308389) (lf 55528894308389)) (node (lf 9003002018649834406036) (lf 7969786154746709934100) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326221) (lf 1008892084880736284)) (node (node (lf 16040452263) (lf 1130500272620437512) (lf 16040452263) (lf 16040452263)) (node (lf 14832804045) (lf 882806693175001126) (lf 14832804045) (lf 14832804045)) (lf 3457381) (lf 9371900838335818137628))) (node (node (node (lf 1269899) (lf 8265123224305089069100) (lf 1269899) (lf 1269899)) (node (lf 106115691389105) (lf 1130512370872401982) (lf 106115691389105) (lf 106115691389105)) (lf 69826572574827) (lf 139647037456456)) (node (node (lf 119857237680266) (lf 119853881704500) (lf 119857237680266) (lf 119857237680266)) (node (lf 182524098199620) (lf 7010429357724455305228) (lf 182524098199620) (lf 182524098199620)) (lf 17114783927) (lf 15435874362)) (node (node (lf 127005338427555) (lf 8265105220901695832128) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211661586583) (lf 828753600967917590) (lf 118211661586583) (lf 118211661586583)) (lf 3211569) (lf 918820090991247388)) (node (node (lf 132504104607889) (lf 137998104789004) (lf 132504104607889) (lf 132504104607889)) (node (lf 139653010940118) (lf 7969885249331675054128) (lf 139653010940118) (lf 139653010940118)) (lf 3457393) (lf 100059182432296)))) (node (node (node (node (lf 1597573) (lf 819749693805723692) (lf 1597573) (lf 1597573)) (node (lf 105015777091751) (lf 1130493676758532122) (lf 105015777091751) (lf 105015777091751)) (lf 15504007331) (lf 3506559)) (node (node (lf 1433745) (lf 119852807700532) (lf 1433745) (lf 1433745)) (node (lf 46734412161093) (lf 7969660047360073564168) (lf 46734412161093) (lf 46734412161093)) (lf 1974511) (lf 116558702215196)) (node (node (lf 120956816359564) (lf 864791191127326774) (lf 120956816359564) (lf 120956816359564)) (node (lf 16107798672) (lf 7969786150348663422988) (lf 16107798672) (lf 16107798672)) (lf 1720444884563640414) (lf 14227947604)) (node (node (lf 95668988559498) (lf 1117004865827848268) (lf 95668988559498) (lf 95668988559498)) (node (lf 12691792317210438565960) (lf 101166210138144) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3375437) (lf 918820090991296540))) (node (node (node (lf 2483134469) (lf 7084369473998944649260) (lf 2483134469) (lf 2483134469)) (node (lf 16644571321) (lf 138002265882656) (lf 16644571321) (lf 16644571321)) (lf 15504007335) (lf 15436144742)) (node (node (lf 12013707411) (lf 1144019866924613684) (lf 12013707411) (lf 12013707411)) (node (lf 56629748359235) (lf 972852292208558088) (lf 56629748359235) (lf 56629748359235)) (lf 2023635) (lf 117659287601196)) (node (node (lf 11208532131) (lf 116553870278714) (lf 11208532131) (lf 11208532131)) (node (lf 1531272257522516036) (lf 101165002129428) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3514795) (lf 139653412798566)) (node (node (lf 1062946280693907620) (lf 9372063005305799114848) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9224371956933029675210) (lf 828753601907441700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473755) (lf 1116978477548503068))) (node (node (node (lf 1368199) (lf 8265006130714777223212) (lf 1368199) (lf 1368199)) (node (lf 69823216705591) (lf 1130507971483648042) (lf 69823216705591) (lf 69823216705591)) (lf 1630363545429098538) (lf 136348502523944)) (node (node (lf 954848892909928580) (lf 1117004865827602484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1663051) (lf 7453376393276635529224) (lf 1663051) (lf 1663051)) (lf 8523800679) (lf 16107044916)) (node (node (lf 125905692565637) (lf 1117015860944044090) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232775721031) (lf 8191237155624174780436) (lf 52232775721031) (lf 52232775721031)) (lf 3227941) (lf 774704902646890524)) (node (node (lf 62125695672361) (lf 1130511267736879112) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332690034775) (lf 999900283486847014) (lf 53332690034775) (lf 53332690034775)) (lf 3457383) (lf 9150566931048665137180))) (node (node (node (lf 42334217805837) (lf 9150593961442522431532) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953518256) (lf 1130514570432561222) (lf 12953518256) (lf 12953518256)) (lf 1648386740367253606) (lf 1035945571099918422)) (node (node (lf 18143888236565) (lf 1117015860944044084) (lf 18143888236565) (lf 18143888236565)) (node (lf 15906480331) (lf 7969660049559096819724) (lf 15906480331) (lf 15906480331)) (lf 2039929) (lf 17046683706)) (node (node (lf 1035923583015338118) (lf 9150620994035402981440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8191327264458147414166) (lf 891813891356016662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3359031) (lf 1008892084880834588)) (node (node (lf 1080969475564880016) (lf 1130525561656688652) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1585320401457315872) (lf 1071965575314260038) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391859) (lf 116553870114856)))) (node (node (node (node (lf 1204363) (lf 918828887084269612) (lf 1204363) (lf 1204363)) (node (lf 105015642841239) (lf 138001058578458) (lf 105015642841239) (lf 105015642841239)) (lf 195719848296484) (lf 1138740)) (node (node (lf 9731940489) (lf 7114014772) (lf 9731940489) (lf 9731940489)) (node (lf 55531042086981) (lf 6051207670890045292552) (lf 55531042086981) (lf 55531042086981)) (lf 16175177905) (lf 139648446742556)) (node (node (lf 778273) (lf 8265096208204882935862) (lf 778273) (lf 778273)) (node (lf 6107603027) (lf 7969885229540465754124) (lf 6107603027) (lf 6107603027)) (lf 140204310257855) (lf 119861129461846)) (node (node (lf 26941055131661) (lf 9372062998708729348180) (lf 26941055131661) (lf 26941055131661)) (node (lf 136904298930389) (lf 891809487940616224) (lf 136904298930389) (lf 136904298930389)) (lf 3490125) (lf 85769020981276))) (node (node (node (lf 10000343173) (lf 954857684640153644) (lf 10000343173) (lf 10000343173)) (node (lf 483381) (lf 1130500274499485732) (lf 483381) (lf 483381)) (lf 15503777959) (lf 774704907143184412)) (node (node (lf 14161240211) (lf 119852807815220) (lf 14161240211) (lf 14161240211)) (node (lf 12027736550504451858498) (lf 7305649318299359805448) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2056371) (lf 12214255668)) (node (node (lf 11476983971) (lf 139646433034298) (lf 11476983971) (lf 11476983971)) (node (lf 119311307530389) (lf 7969732111551181389844) (lf 119311307530389) (lf 119311307530389)) (lf 3227913) (lf 774704900767809564)) (node (node (lf 11879702699) (lf 1130484879457419272) (lf 11879702699) (lf 11879702699)) (node (lf 9224371956382669815962) (lf 7969786163542802956324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408225) (lf 8486421093999130017820))) (node (node (node (lf 1188989886728839172) (lf 9371810775139363586092) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 140200551833775) (lf 1130512369932877872) (lf 140200551833775) (lf 140200551833775)) (lf 16175177957) (lf 963864887317676076)) (node (node (lf 117657878806662) (lf 116555346772020) (lf 117657878806662) (lf 117657878806662)) (node (lf 1486246157188956235) (lf 5534689831825006821388) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7986798647) (lf 12885426234)) (node (node (lf 125355399856260) (lf 136347495776314) (lf 125355399856260) (lf 125355399856260)) (node (lf 65426780905495) (lf 8191327227616722354196) (lf 65426780905495) (lf 65426780905495)) (lf 3309863) (lf 8264916049926136627228)) (node (node (lf 1369155863667154988) (lf 1103500665089097736) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 69825364451415) (lf 7969885243834116915238) (lf 69825364451415) (lf 69825364451415)) (lf 3506539) (lf 1116978477548781596))) (node (node (node (lf 95118293082253) (lf 918834384642424884) (lf 95118293082253) (lf 95118293082253)) (node (lf 5033746499) (lf 1130534363252768862) (lf 5033746499) (lf 5033746499)) (lf 140203907735727) (lf 119856096428122)) (node (node (lf 1946378253) (lf 136347495776308) (lf 1946378253) (lf 1946378253)) (node (lf 15906480325) (lf 7969669056758351577100) (lf 15906480325) (lf 15906480325)) (lf 25233924184) (lf 14630469704)) (node (node (lf 22542605918217) (lf 1008923970718318664) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798001593970114710) (lf 7969876227838769135638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162439) (lf 1116978477548339228)) (node (node (lf 3959873587) (lf 1103490770289606676) (lf 3959873587) (lf 3959873587)) (node (lf 15101321437) (lf 7453376426261984362564) (lf 15101321437) (lf 15101321437)) (lf 3408249) (lf 139646432870440))))) (node (node (node (node (node (lf 286739) (lf 7114014760) (lf 286739) (lf 286739)) (node (lf 1387137825643986964) (lf 1130507970141470742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913040483) (lf 8191327255104513048646) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 6346382602072256233604) (lf 100062672109620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 13624729795) (lf 7305541231908302716936) (lf 13624729795) (lf 13624729795)) (lf 1974385) (lf 1144050654123114616)) (node (node (lf 86322065875085) (lf 981884780365168694) (lf 86322065875085) (lf 86322065875085)) (node (lf 8707854107422429315212) (lf 101164465258508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056429) (lf 17046683720)) (node (node (lf 1342104577746755618) (lf 1144037459110920264) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 53332287348809) (lf 738675003700281370) (lf 53332287348809) (lf 53332287348809)) (lf 3457353) (lf 7822239228152575868956))) (node (node (node (lf 1597603) (lf 1026915279751774252) (lf 1597603) (lf 1597603)) (node (lf 9076626847213796245654) (lf 1130525562596212762) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9003074083391570215076) (lf 13691314252)) (node (node (lf 1450129) (lf 918839882200645684) (lf 1450129) (lf 1450129)) (node (lf 125908377182341) (lf 7305586267904576503816) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 15301640232)) (node (node (lf 778263) (lf 954868679756480570) (lf 778263) (lf 778263)) (node (lf 14295916691) (lf 7969669061156398088212) (lf 14295916691) (lf 14295916691)) (lf 1148555359906676926) (lf 123159932829786)) (node (node (lf 3020201997) (lf 1035947768177016922) (lf 3020201997) (lf 3020201997)) (node (lf 52232909840411) (lf 122058139484192) (lf 52232909840411) (lf 52232909840411)) (lf 3490133) (lf 954848888547246108))) (node (node (node (lf 13221601413) (lf 94565114003500) (lf 13221601413) (lf 13221601413)) (node (lf 532509) (lf 138001058676774) (lf 532509) (lf 532509)) (lf 16712081637) (lf 94567060045864)) (node (node (lf 10182981046450943836164) (lf 139646433034292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 126458200121478) (lf 828759097586614280) (lf 126458200121478) (lf 126458200121478)) (lf 2040053) (lf 14227767348)) (node (node (lf 1351717) (lf 1144030862041055290) (lf 1351717) (lf 1351717)) (node (lf 119311307415701) (lf 8191102047635353419796) (lf 119311307415701) (lf 119311307415701)) (lf 3195149) (lf 918820090991149084)) (node (node (lf 12819226795) (lf 1130493675550572552) (lf 12819226795) (lf 12819226795)) (node (lf 15101305045) (lf 828759099599880230) (lf 15101305045) (lf 15101305045)) (lf 3375461) (lf 8486457122796149047324))) (node (node (node (lf 9664798854) (lf 8265096202707324796972) (lf 9664798854) (lf 9664798854)) (node (lf 4362592305) (lf 138002266783818) (lf 4362592305) (lf 4362592305)) (lf 15906480301) (lf 9060286522)) (node (node (lf 6107389979) (lf 1144031961552699444) (lf 6107389979) (lf 6107389979)) (node (lf 119860392116362) (lf 6272559594774731063308) (lf 119860392116362) (lf 119860392116362)) (lf 16712130743) (lf 14630469690)) (node (node (lf 1324087979945549858) (lf 1116998268757803072) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 119311441649815) (lf 891795194289324054) (lf 119311441649815) (lf 119311441649815)) (lf 3309867) (lf 85765799706652)) (node (node (lf 106114751766673) (lf 1103463281961631756) (lf 106114751766673) (lf 106114751766673)) (node (lf 1144037465621479638) (lf 972878686393663536) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3375473) (lf 1035922479140667432)))) (node (node (node (node (lf 1138821) (lf 1035947767908483112) (lf 1138821) (lf 1138821)) (node (lf 105015777091763) (lf 1130525562327777302) (lf 105015777091763) (lf 105015777091763)) (lf 15369789635) (lf 3383707)) (node (node (lf 7527046286980775231620) (lf 4832313396) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1613893) (lf 666607513789169672) (lf 1613893) (lf 1613893)) (lf 24696987696) (lf 10469457948)) (node (node (lf 120956816408724) (lf 1080963973643714614) (lf 120956816408724) (lf 120956816408724)) (node (lf 16175079569) (lf 7969732107153134878732) (lf 16175079569) (lf 16175079569)) (lf 137455329968348) (lf 117661971955796)) (node (node (lf 783720904639398026) (lf 9150548943038434689100) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526963769429) (lf 828753601236353050) (lf 66526963769429) (lf 66526963769429)) (lf 3244363) (lf 819740901202378780))) (node (node (node (lf 2483101701) (lf 1116987273641361452) (lf 2483101701) (lf 2483101701)) (node (lf 12886417590) (lf 138000520839200) (lf 12886417590) (lf 12886417590)) (lf 13208400242012121219110) (lf 15033491552)) (node (node (lf 1812127763) (lf 1035933474257109044) (lf 1812127763) (lf 1812127763)) (node (lf 1026937276495052932) (lf 101164196823048) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007251) (lf 105564659515436)) (node (node (lf 2617548835) (lf 105560230330426) (lf 2617548835) (lf 2617548835)) (node (lf 14698569875) (lf 7305604288900155785236) (lf 14698569875) (lf 14698569875)) (lf 3227907) (lf 136354475212896)) (node (node (lf 130304007577765) (lf 9372063002007264231514) (lf 130304007577765) (lf 130304007577765)) (node (lf 1558295504352788506) (lf 999906875724562464) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359067) (lf 1035913683047874588))) (node (node (node (lf 7231862348606289805445) (lf 7527136367765052981292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564735) (lf 1130522264866586662) (lf 1564735) (lf 1564735)) (lf 16644964580) (lf 117656804573224)) (node (node (lf 954848892909928580) (lf 1008918473160097844) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48933166948361) (lf 972878683709308936) (lf 48933166948361) (lf 48933166948361)) (lf 8121147495) (lf 15301640244)) (node (node (lf 88253503491431971867082756) (lf 1144034160575987770) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9003002017000365523092) (lf 7969849205141493235732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195157) (lf 774704901304713244)) (node (node (lf 16040583343) (lf 138001058430984) (lf 16040583343) (lf 16040583343)) (node (lf 14832803997) (lf 891813892429758502) (lf 14832803997) (lf 14832803997)) (lf 3506533) (lf 9150548916650155622428))) (node (node (node (lf 1400971) (lf 8486484153190006341676) (lf 1400971) (lf 1400971)) (node (lf 106115624272048) (lf 1130514569895690302) (lf 106115624272048) (lf 106115624272048)) (lf 69826572574823) (lf 1008922873824018516)) (node (node (lf 981870491076804746) (lf 1117012562409111604) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 182524098199564) (lf 7231790286609372577804) (lf 182524098199564) (lf 182524098199564)) (lf 16577781975) (lf 868410)) (node (node (lf 127005875298467) (lf 9150548936441364922432) (lf 127005875298467) (lf 127005875298467)) (node (lf 122609976533143) (lf 7969741119849947774998) (lf 122609976533143) (lf 122609976533143)) (lf 3244337) (lf 954848888547082268)) (node (node (lf 864788446912544912) (lf 1130493675819008012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 139652943790294) (lf 8191327243009885143088) (lf 139652943790294) (lf 139652943790294)) (lf 3482023) (lf 3892740136)))) (node (node (node (node (lf 1204359) (lf 94561892728876) (lf 1204359) (lf 1204359)) (node (lf 105015777091735) (lf 1130494776270176282) (lf 105015777091735) (lf 105015777091735)) (lf 1876069) (lf 10470088732)) (node (node (lf 1433739) (lf 123151745237044) (lf 1433739) (lf 1433739)) (node (lf 55530505183301) (lf 8191020976244990836744) (lf 55530505183301) (lf 55530505183301)) (lf 16175194289) (lf 126454307012636)) (node (node (lf 270363) (lf 954863182198407222) (lf 270363) (lf 270363)) (node (lf 16107962512) (lf 891813890684928012) (lf 16107962512) (lf 16107962512)) (lf 1720444884563640382) (lf 131955623329876)) (node (node (lf 1417261) (lf 9372062994310682837068) (lf 1417261) (lf 1417261)) (node (lf 123709622509781) (lf 891803990382395424) (lf 123709622509781) (lf 123709622509781)) (lf 3391821) (lf 954848888547131420))) (node (node (node (lf 4630618117) (lf 864785690750566444) (lf 4630618117) (lf 4630618117)) (node (lf 4228341803) (lf 138003608223776) (lf 4228341803) (lf 4228341803)) (lf 16040911047) (lf 16107233392)) (node (node (lf 14161191059) (lf 112155286896692) (lf 14161191059) (lf 14161191059)) (node (lf 56630687899719) (lf 999873890375434248) (lf 56630687899719) (lf 56630687899719)) (lf 2023603) (lf 119858310889516)) (node (node (lf 11476967587) (lf 117653516124218) (lf 11476967587) (lf 11476967587)) (node (lf 1531272257522515988) (lf 891794094777696276) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3383707) (lf 16643981418)) (node (node (lf 1062946280693907596) (lf 1144050653250650218) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9224371956933029675162) (lf 7969741127546529169444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490139) (lf 1144000075715379228))) (node (node (node (lf 1630343) (lf 8486367059599694495788) (lf 1630343) (lf 1630343)) (node (lf 8523341879) (lf 1130512369530224682) (lf 8523341879) (lf 8523341879)) (lf 1630363545428901930) (lf 94567328546860)) (node (node (lf 116558702747780) (lf 1144026463994478644) (lf 116558702747780) (lf 116558702747780)) (node (lf 58829979623499) (lf 7969885227341442498568) (lf 58829979623499) (lf 58829979623499)) (lf 8523800663) (lf 16643981364)) (node (node (lf 94569074278532) (lf 1144037459110920250) (lf 94569074278532) (lf 94569074278532)) (node (lf 52232775720983) (lf 7969885233938512265236) (lf 52232775720983) (lf 52232775720983)) (lf 3162407) (lf 7527046286976412385308)) (node (node (lf 62126769446953) (lf 1103490769484300296) (lf 62126769446953) (lf 62126769446953)) (node (lf 69825498701915) (lf 1071957877524906022) (lf 69825498701915) (lf 69825498701915)) (lf 3391851) (lf 9371927859933582409756))) (node (node (node (lf 1206988891270258692) (lf 1116987273641803820) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1597507) (lf 1103500669249847366) (lf 1597507) (lf 1597507)) (lf 1648386740300103782) (lf 1117010364392734806)) (node (node (lf 18143888236557) (lf 1144037459110920244) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758980237) (lf 8191020978444014092300) (lf 13758980237) (lf 13758980237)) (lf 206716307161176) (lf 13690830920)) (node (node (lf 1035927981061849222) (lf 1116998268758081600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798002144061571222) (lf 972878684648833046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408183) (lf 1035913683047710748)) (node (node (lf 1080969475564863632) (lf 1130488178797658132) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 193520556818464) (lf 972888582535184458) (lf 193520556818464) (lf 193520556818464)) (lf 3424627) (lf 119852807651368)))) (node (node (node (node (lf 1335435) (lf 954857684640104492) (lf 1335435) (lf 1335435)) (node (lf 100617327796375) (lf 1130507970409906202) (lf 100617327796375) (lf 100617327796375)) (lf 15369789637) (lf 12214919222)) (node (node (lf 11879456909) (lf 131948912001076) (lf 11879456909) (lf 11879456909)) (node (lf 97926090784102505085681668) (lf 6124994647185017716744) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175177905) (lf 11543085096)) (node (node (lf 221207) (lf 9150539923744552026166) (lf 221207) (lf 221207)) (node (lf 6107619411) (lf 8781559983183671934988) (lf 6107619411) (lf 6107619411)) (lf 140203773386943) (lf 123159664394326)) (node (node (lf 3020251173) (lf 9150566962934502342742) (lf 3020251173) (lf 3020251173)) (node (lf 136354006221012) (lf 999895880608120864) (lf 136354006221012) (lf 136354006221012)) (lf 3375445) (lf 1080949679992553500))) (node (node (node (lf 11074084997) (lf 981879282807029804) (lf 11074084997) (lf 11074084997)) (node (lf 483373) (lf 138001058660388) (lf 483373) (lf 483373)) (lf 9076870067985174806694) (lf 85771235573788)) (node (node (lf 7748434236364146507923) (lf 123151745351732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1468229559387750471) (lf 7969732104954111623176) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1859795) (lf 475188)) (node (node (lf 12013854883) (lf 1117004865827602490) (lf 12013854883) (lf 12013854883)) (node (lf 121510330785989) (lf 8191093040436098662420) (lf 121510330785989) (lf 121510330785989)) (lf 3260681) (lf 85765396955164)) (node (node (lf 11879702695) (lf 1103464381204840456) (lf 11879702695) (lf 11879702695)) (node (lf 15101305051) (lf 882806693040783396) (lf 15101305051) (lf 15101305051)) (lf 3440993) (lf 918820093004709916))) (node (node (node (lf 79174032212100) (lf 1008900880974020652) (lf 79174032212100) (lf 79174032212100)) (node (lf 139650863194294) (lf 1130514568956166192) (lf 139650863194294) (lf 139650863194294)) (lf 16175177933) (lf 9328607284)) (node (node (lf 963870385950048390) (lf 1080980466318344244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1486246157188948034) (lf 5682263784414951669772) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 7986667575) (lf 589882)) (node (node (lf 1026915284114751620) (lf 139646433312826) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103367511432038939215151174) (lf 7231817313704694988822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247) (lf 8486276978811053899804)) (node (node (lf 1369155863667154984) (lf 1130522262853320712) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123710025195735) (lf 8191327237512327004198) (lf 123710025195735) (lf 123710025195735)) (lf 3162479) (lf 9372062967922403770396))) (node (node (node (lf 112710479126669) (lf 954863182198259764) (lf 112710479126669) (lf 112710479126669)) (node (lf 13356277955) (lf 5460866824533992112136) (lf 13356277955) (lf 13356277955)) (lf 139654084813030) (lf 1117015861950873696)) (node (node (lf 18143888187405) (lf 139646433312820) (lf 18143888187405) (lf 18143888187405)) (node (lf 13758931085) (lf 828747003226963980) (lf 13758931085) (lf 13758931085)) (lf 16711884985) (lf 15033172040)) (node (node (lf 26940786663433) (lf 1117010363385823304) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777753) (lf 8191237156723686408214) (lf 1777753) (lf 1777753)) (lf 3211591) (lf 1144000075715215388)) (node (node (lf 12282388643) (lf 1130488178931875862) (lf 12282388643) (lf 12282388643)) (node (lf 15101321433) (lf 8191246189211708604484) (lf 15101321433) (lf 15101321433)) (lf 3424633) (lf 4832313384))))) (node (node (node (node (node (lf 548899) (lf 131948912001064) (lf 548899) (lf 548899)) (node (lf 1499191) (lf 1103489670912180246) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 8781623065464292442182) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 7526974222789667537028) (lf 1080963973643681844) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 14161600707) (lf 7969624018563054534664) (lf 14161600707) (lf 14161600707)) (lf 24696987758) (lf 10469310492)) (node (node (lf 121506572230805) (lf 1008906378532044854) (lf 121506572230805) (lf 121506572230805)) (node (lf 16175079629) (lf 882782497342226444) (lf 16175079629) (lf 16175079629)) (lf 2056413) (lf 116561923440716)) (node (node (lf 1342130966025822242) (lf 136347495776328) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 66526963769431) (lf 101165404782618) (lf 66526963769431) (lf 66526963769431)) (lf 3490121) (lf 8043600157037493141532))) (node (node (node (lf 7158066364012550996100) (lf 1035922479140732972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651826838) (lf 1130534358689366042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 14228185172)) (node (node (lf 1204243) (lf 954868679756480564) (lf 1204243) (lf 1204243)) (node (lf 1026937276964839618) (lf 7969669054559328321544) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 811059) (lf 16643981352)) (node (node (lf 4362346525) (lf 981890277923356730) (lf 4362346525) (lf 4362346525)) (node (lf 14698602707) (lf 8191029990041315360788) (lf 14698602707) (lf 14698602707)) (lf 3162371) (lf 136354072559706)) (node (node (lf 97318390292645) (lf 8855473103149164445786) (lf 97318390292645) (lf 97318390292645)) (node (lf 1558297154224275530) (lf 891817184522125344) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359063) (lf 963856087936204828))) (node (node (node (lf 11074183301) (lf 1080958476085575724) (lf 11074183301) (lf 11074183301)) (node (lf 434221) (lf 1130507971215212582) (lf 434221) (lf 434221)) (lf 16108011748) (lf 9060286504)) (node (node (lf 117108525670547) (lf 954875276826345524) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933166964805) (lf 7231916385199915925512) (lf 48933166964805) (lf 48933166964805)) (lf 2007269) (lf 14362001460)) (node (node (lf 29140078370853) (lf 1035947767908483130) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510330671253) (lf 7969759133148945661972) (lf 121510330671253) (lf 121510330671253)) (lf 3244301) (lf 954848888546983964)) (node (node (lf 16040452267) (lf 1130494775062216712) (lf 16040452267) (lf 16040452267)) (node (lf 15101305037) (lf 7969786164642314584102) (lf 15101305037) (lf 15101305037)) (lf 3391845) (lf 8855392004271011168284))) (node (node (node (lf 9664798852) (lf 9150539918246993887276) (lf 9664798852) (lf 9664798852)) (node (lf 4362592289) (lf 134704671424600) (lf 4362592289) (lf 4362592289)) (lf 1957999) (lf 136348502523962)) (node (node (lf 120407060603027) (lf 1008926169741606964) (lf 120407060603027) (lf 120407060603027)) (node (lf 1679437) (lf 6493920523659648335884) (lf 1679437) (lf 1679437)) (lf 17114783975) (lf 15033172026)) (node (node (lf 1324114368224616482) (lf 8265096213702441074752) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 135804250415255) (lf 972859988789952534) (lf 135804250415255) (lf 135804250415255)) (lf 3326251) (lf 864776894657495068)) (node (node (lf 132504104607917) (lf 1130484879725854732) (lf 132504104607917) (lf 132504104607917)) (node (lf 123160269373654) (lf 7969876242132420296752) (lf 123160269373654) (lf 123160269373654)) (lf 3408241) (lf 94565113888808)))) (node (node (node (node (lf 1204357) (lf 119853881704488) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 1130534358420930582) (lf 101717107957927) (lf 101717107957927)) (lf 15369789603) (lf 3408255)) (node (node (lf 1187979) (lf 112155286782004) (lf 1187979) (lf 1187979)) (node (lf 46734143692867) (lf 7231790284410349322248) (lf 46734143692867) (lf 46734143692867)) (lf 16175194349) (lf 10469572636)) (node (node (lf 120956816408716) (lf 1144014369366425654) (lf 120956816408716) (lf 120956816408716)) (node (lf 16107962572) (lf 828753600296828940) (lf 16107962572) (lf 16107962572)) (lf 2089087) (lf 123159530176596)) (node (node (lf 95669055742090) (lf 8855419052257054507084) (lf 95669055742090) (lf 95669055742090)) (node (lf 66526426865737) (lf 747687700647411744) (lf 66526426865737) (lf 66526426865737)) (lf 3293515) (lf 8855256896282189807644))) (node (node (node (lf 4630585349) (lf 1144008871808237612) (lf 4630585349) (lf 4630585349)) (node (lf 136352328261814) (lf 138001460477984) (lf 136352328261814) (lf 136352328261814)) (lf 13208400238163494748198) (lf 15033524320)) (node (node (lf 10134659219) (lf 105560230330420) (lf 10134659219) (lf 10134659219)) (node (lf 1026937276964839556) (lf 882780298318970888) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2056439) (lf 11543314476)) (node (node (lf 2885984291) (lf 1116998268757737530) (lf 2885984291) (lf 2885984291)) (node (lf 1744981) (lf 7969687075554907602964) (lf 1744981) (lf 1744981)) (lf 3318163) (lf 139653010145376)) (node (node (lf 130303739076749) (lf 9150621011627589025888) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610245066907) (lf 909835981346619424) (lf 122610245066907) (lf 122610245066907)) (lf 3391835) (lf 85769021095964))) (node (node (node (lf 1122439) (lf 7822284272944942678060) (lf 1122439) (lf 1122439)) (node (lf 69823350956091) (lf 1130500274902138922) (lf 69823350956091) (lf 69823350956091)) (lf 61030076604459) (lf 123154362794024)) (node (node (lf 116558702747794) (lf 1035940071326974004) (lf 116558702747794) (lf 116558702747794)) (node (lf 1477229061188665412) (lf 7305793433487435923464) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 8121147479) (lf 15435874356)) (node (node (lf 88255274414894044026257412) (lf 1035951066443415610) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9003002018649834291348) (lf 7305793440084505690132) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227925) (lf 6715389547731715719196)) (node (node (lf 8781505959783715651750) (lf 1130507969201946632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832738461) (lf 909828290939273254) (lf 14832738461) (lf 14832738461)) (lf 3359079) (lf 8486484144393913319452))) (node (node (node (lf 1663115) (lf 981879283881033772) (lf 1663115) (lf 1663115)) (node (lf 12953567416) (lf 1103490773510832196) (lf 12953567416) (lf 12953567416)) (lf 69826438324327) (lf 1117009264881107028)) (node (node (lf 119857170497674) (lf 1144034160575987764) (lf 119857170497674) (lf 119857170497674)) (node (lf 182524098150412) (lf 7305577262904345001996) (lf 182524098150412) (lf 182524098150412)) (lf 16577781943) (lf 16107044922)) (node (node (lf 127005875364007) (lf 9150566950839874437184) (lf 127005875364007) (lf 127005875364007)) (node (lf 135804653068439) (lf 7969786155846221561878) (lf 135804653068439) (lf 135804653068439)) (lf 3309873) (lf 963856087936040988)) (node (node (lf 1080969475564880044) (lf 1130496974353940492) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1843297) (lf 972885284000301124) (lf 1843297) (lf 1843297)) (lf 3506545) (lf 4832264232)))) (node (node (node (node (lf 1335431) (lf 864785690750517292) (lf 1335431) (lf 1335431)) (node (lf 135802505339063) (lf 1130496975293464602) (lf 135802505339063) (lf 135802505339063)) (lf 195719848542276) (lf 1105960)) (node (node (lf 1433735) (lf 125351036928052) (lf 1433735) (lf 1433735)) (node (lf 55531042054213) (lf 5682272789415183171592) (lf 55531042054213) (lf 55531042054213)) (lf 16175194289) (lf 131951865233436)) (node (node (lf 270359) (lf 1008906378532159542) (lf 270359) (lf 270359)) (node (lf 1728595) (lf 972878683977744396) (lf 1728595) (lf 1728595)) (lf 1720444884563509310) (lf 136353669906516)) (node (node (lf 26941055131685) (lf 8265105231896812109908) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762043093) (lf 999890383049900064) (lf 136903762043093) (lf 136903762043093)) (lf 3440973) (lf 981870486714007580))) (node (node (node (lf 4630683653) (lf 94562832302124) (lf 4630683653) (lf 4630683653)) (node (lf 3959775259) (lf 138004682096672) (lf 3959775259) (lf 3959775259)) (lf 16040911015) (lf 16644104312)) (node (node (lf 10403111059) (lf 116553870278708) (lf 10403111059) (lf 10403111059)) (node (lf 1468220762355195970) (lf 6272631650169745866760) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2056419) (lf 123156845821996)) (node (node (lf 12013838499) (lf 123151745351738) (lf 12013838499) (lf 12013838499)) (node (lf 1531270608053633044) (lf 972858889278324756) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761) (lf 17046683754)) (node (node (lf 1062944631225090188) (lf 1130480481410842632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9224371956933029609626) (lf 7969759141945038684196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3318163) (lf 7822338307344378200092))) (node (node (node (lf 145138219294724) (lf 864785693569187884) (lf 145138219294724) (lf 145138219294724)) (node (lf 140200686117047) (lf 1130525563669954602) (lf 140200686117047) (lf 140200686117047)) (lf 1630361895557480490) (lf 94567328596012)) (node (node (lf 118209782145171) (lf 981901273039798324) (lf 118209782145171) (lf 118209782145171)) (node (lf 1486237360156401730) (lf 8191246156226359771144) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 8523800631) (lf 17046683700)) (node (node (lf 125355869642914) (lf 126450951569466) (lf 125355869642914) (lf 125355869642914)) (node (lf 48934106488855) (lf 8191246162823429537812) (lf 48934106488855) (lf 48934106488855)) (lf 3211559) (lf 7822194192156302082076)) (node (node (lf 1369129474381414440) (lf 1130512367248523272) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 69825498701911) (lf 7453367402570055188518) (lf 69825498701911) (lf 69825498701911)) (lf 3441003) (lf 8855446047466539712540))) (node (node (node (lf 1207006483456303108) (lf 100059450884148) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 4765294659) (lf 1103503967784779846) (lf 4765294659) (lf 4765294659)) (lf 140203907735783) (lf 1035947770123173978)) (node (node (lf 2214830107) (lf 1117019159478976564) (lf 2214830107) (lf 2214830107)) (node (lf 112713566560397) (lf 8781316788803793485836) (lf 112713566560397) (lf 112713566560397)) (lf 25233924214) (lf 14227767368)) (node (node (lf 1035927981531652230) (lf 1117004865827602504) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9076770979996205891734) (lf 999900282413105174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3350935) (lf 85769020932124)) (node (node (lf 3691421747) (lf 137998641659924) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457315872) (lf 999917876880851032) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3252619) (lf 123151745187880)))) (node (node (node (node (lf 1597579) (lf 963864884029063212) (lf 1597579) (lf 1597579)) (node (lf 105015642742935) (lf 1103490770692259866) (lf 105015642742935) (lf 105015642742935)) (lf 15369789605) (lf 1138746)) (node (node (lf 1187981) (lf 136347495383092) (lf 1187981) (lf 1187981)) (node (lf 125908377182403) (lf 6493929528659879837704) (lf 125908377182403) (lf 125908377182403)) (lf 1974449) (lf 426024)) (node (node (lf 516123) (lf 9150593966940080570422) (lf 516123) (lf 516123)) (node (lf 14430150867) (lf 8781623033578455236620) (lf 14430150867) (lf 14430150867)) (lf 1148555360443678942) (lf 14362165334)) (node (node (lf 24741897609229) (lf 9150593984532266614870) (lf 24741897609229) (lf 24741897609229)) (node (lf 136354476007638) (lf 107764488110112) (lf 136354476007638) (lf 136354476007638)) (lf 3391829) (lf 1116978477548388380))) (node (node (node (lf 13221568645) (lf 1008900880973905964) (lf 13221568645) (lf 13221568645)) (node (lf 483357) (lf 1130496976098770982) (lf 483357) (lf 483357)) (lf 16175128805) (lf 981870490002604060)) (node (node (lf 1220629) (lf 126450682888244) (lf 1220629) (lf 1220629)) (node (lf 1468229559387742274) (lf 828753600028393480) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1859763) (lf 12885426228)) (node (node (lf 12013887651) (lf 1144026463994478650) (lf 12013887651) (lf 12013887651)) (node (lf 117112149942421) (lf 828753600833699860) (lf 117112149942421) (lf 117112149942421)) (lf 3293449) (lf 819740897712603164)) (node (node (lf 12819243183) (lf 1130485978969063432) (lf 12819243183) (lf 12819243183)) (node (lf 14832853205) (lf 7453376408669798318116) (lf 14832853205) (lf 14832853205)) (lf 3473761) (lf 9150503880653881835548))) (node (node (node (lf 79174032212100) (lf 1116987273641525292) (lf 79174032212100) (lf 79174032212100)) (node (lf 139650863194286) (lf 1130534360165761072) (lf 139650863194286) (lf 139650863194286)) (lf 16175177901) (lf 9060286516)) (node (node (lf 1269787) (lf 1117009263874179124) (lf 1269787) (lf 1269787)) (node (lf 981896882577490058) (lf 666609712812425228) (lf 981896882577490058) (lf 981896882577490058)) (lf 17114800375) (lf 13690830906)) (node (node (lf 125355869642884) (lf 954868679756546112) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311441748119) (lf 7305604289999667413014) (lf 119311441748119) (lf 119311441748119)) (lf 3162411) (lf 8855211860285916020764)) (node (node (lf 106114751783085) (lf 1103503963624030216) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862875) (lf 7969786166841337839658) (lf 140202833862875) (lf 140202833862875)) (lf 3285391) (lf 94561490010152))) (node (node (node (lf 95118293049477) (lf 981884780365135924) (lf 95118293049477) (lf 95118293049477)) (node (lf 13624713411) (lf 5682227753418909384712) (lf 13624713411) (lf 13624713411)) (lf 131957436235950) (lf 1117019160485757030)) (node (node (lf 2214830101) (lf 1144050653250650164) (lf 2214830101) (lf 2214830101)) (node (lf 14832738445) (lf 7231817308207136849932) (lf 14832738445) (lf 14832738445)) (lf 1121531563521802424) (lf 868424)) (node (node (lf 26940786647049) (lf 1117012562409111624) (lf 26940786647049) (lf 26940786647049)) (node (lf 53332287348821) (lf 7969885235038023893014) (lf 53332287348821) (lf 53332287348821)) (lf 3293511) (lf 819740897981153308)) (node (node (lf 12282388627) (lf 137998775877654) (lf 12282388627) (lf 12282388627)) (node (lf 15101305049) (lf 8191327254005001420868) (lf 15101305049) (lf 15101305049)) (lf 3449251) (lf 116553870164008))))))
set_option maxRecDepth 524288 in
private def p19452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33660bd802d00ad335e29d856c991714040df82608acb16dc2b24a3b9476293c0368c8a99ab01441b180da99a704d40da4cd184e208ca2c0c5770b01333e24a81f2835301a40d4818e8357010c0d5813502a931c60368c70992f04cc64b4ccd8a76151a1d4c31d07a60ea2665c501037e097a664c31b0665331e63280b10225331611d8844998714140dc81b7198306ec0c94cbf893e07c265ec5650a9316dc2a44cb3893e07ca657c777192708ec3cd4c718276070c0c946d18dda08ec3684c29801e00e408980ec947b070424b8480944730fc1f94a13846209ba442c23b1109281626584f68b5f18242d749f7987e13e22fec5ff0bf9190e50e8c771409167e63b8a1a8abf18242cf44318abe10c40eb460b8a020734294c4930901057e306860b18b100f601e852880c3285c2278a22807b074464e815f18ea29140bc817d147a2734321803d00c11ad661489c082bf057c35a49f593fa27a6280821504c11ad60e88a008d3b02c463245298fc208ec3ef41d984761d420b0c16103b2279c07989e883b303f407a89f482c327dc50880f913d5057e0af805f001e319434e81790d56140c35a803d0a52284c071868882bf058463e850702be003c6328c7103b205f465989c30086011c08789b7137603f43444c7f80a231fa0afcc7d02c2073463881d91966057c64985010905324e280843f090131c663889c883b3073428084830902109c24281d882c305846578c65004601ac2818c771926283c63e8a03089e0b94505ca33022e282a657c04f195e003c63f89fc995f013c4fe821518e60172649c8450fd308ec414416198fa140c0b0886f0fce21140be8cb301ca27244e0813118ca061c010800f0046029c058856302b230cc4dd85f70846276429689d304f200dc0044161941e058463e8503096e12bc2808a03089e324c4fe8c650042003c0aa8cb30fd127f665789fd022a27fa649ca0f18fa280c22781610a0612dc257850118ee32f40908115146a270c1f6836d02fa324a65ec1610a0612dc25789c1144605f461b8c93887a324a501ca2b022a045c50b8c7714051fa664987e9084e10f42358c370a5d32ee302855e947308ec41749ed947227b44f74cb9807a017a65bc04f0146019265ac03918cd15662fb8558996705e40be89c49473068c0cd8a388a7717dc29d4cb18a06276461b89d6995b05f46564a01993a280463b8a15022a28a2500cc9d1402045c5144063809e00ec0314caf822e047450849ed832e27b2656c02b00ad29ce524842914e5151630385449443140c50a8a23085230dc5104cab981a1712641c4a9190617122bfcca50242295a2aac6070ac114be52481d983b232a2294c507007200ec08840038aaa156c294852f0a6e15fc001805a995304c40b34c8180d2140c6404ca58a0614046524ca7838a064a652c36d07d9296e52e8c3714b531de0358c76994700f41bc4ca18c0e15aa64fc03b00b9289603780988adf14bc2b74a0d941a289409289fc941b04740908a0c8007000c15c4c9d83921404130821318d9326e23788269933285c08e8a02992f0724029821302e131b62808c6c992b14040c1880908de200a649c5010fce1fa423787e49923081c1318c90990b32142aa4c9183ae10e40b24c8f8c0a1552646c505036a06e403681c5191704d40c94c6f8c0a15ea321c50118dd18f6283806900d6043c32181830c79322628180eb80d603aa63ac4bb095e0144029822518e9321e135825e990b181429b454d8c0e1532641c60d0be131f60368c7c99030bd4171460f8c1e175630485d498ff085406c4c778a0631da63ec1c5031d283e5078a3682af055c008815e941f140c08a8117144e283c63dc06b18ed31e6098816498ef02dc0774c758a02025c1304c738a02024c1304c7182fa1a722f5c34501a114c629885ea98df024c0508c6d84e6097a635c4cb0a6a1452634c03f00bd319e04d806098cb140c631c06b01dd303e2658c0e98c311dc2904c5f8722310a62ec4c9072e13fa624c3cf189114ce2d284f90a66180a29ac5350c15316e26684f498b3132c28b45718c1215c229ac5350bf213e262bc4d9056a0d7262ac4e5098a08ac27f4c53899613e22b9c60d0ae531461f8859f0c1216ea627c3c10a1917d62fa84a88b4317fc2d04c4d8a02137c29045ad8c1a16b2625c5ad0c1a17e22d3c60d0b4d07ae13881e383d6078c04c4c4980fa043a623c1c30319311628984870c1618342f24c4389ea31061f88c3f8bfa17fc2de4c3d870230ee18c83329873003c01182a8986f01bc14282e48ad302bc06541d983b210e62aa84318c0a15a2161c5010a1904e602a82c3086210e42614137826e04e42614c3580aa0b0a160c055058130ce03782e4986313f41d043f587aa0fd2617c4650a1930b626284df09fd0de6027806085bf01bc16f437386f212cc1b94c2b87f61432614c9d9074a2782612c06f04fe3092613c05504fa0b0a02fc04f0146017a612c2f105bd308e25c84ad18430f3c2864c1f838e063a60ec2d508a9306e27b8419183317ec2e3c6090b8d305e25c84ad08ca30561e3850c98270b541d64c11816a02ec0864c0f89ee14542fc8c0d8c1a182a605c39109f530261918325004d25ae1e9831d074d0b3e1c282ce92c325841c3838912c525864b0839112d525b64b68971070a2592167c2b5059d) (ReplayFast.packedGroup 6 0x173a2bbc5770bc516ae2db85e08af3177c2d5452b8c0e14aa2a8c6070af114b63038550895317c425440098a5a0022295c52b0011149e29380089023138c62e480f8a023182406c06d188d0236034808c811301a4044417180a605c2170c06f05c105d6029817482e7014c0b9417780a605da0c9c06d03250636036818c832301b40c845258a021492290c5010a41147e280851e8a471404291434b89920d2a1dac50307690ede28183b68773140c1dc43b38a060eca06cc05101b1037602880dc810f01a4043408580d20212045c0690115036e02880da884b131c212434f89920d3a1a4c4c906910d36264834c89ff131427f40e980d603a2076c06b01d90eee28183ba858b0154162405d85a60172401c06d19811f960708cb08cf70a14160467981c2278a33bc0e113c1190e07089dc8c8303844ec463f81c2275a31ec0e113a518ee07089ca8c1703844e4459f81c2271a2bfc0e11389158607089c28a5f03844df44bb81c226ea21cc0e1136d10c607089c0874b073404c41dd8862061a0b0c2fd062505660ac84610a1904ae650856080bb0b9425d84af00ba31dc321405d85ca0174645406187ae21a202ec2e50a5e31d42cf80a100c201b402e8cc080c3167c172852f18ea04ac0308507021e028464f8161195d04ae1728c751969018617284af097614bc1128c75037e141c25b810f0256329451e843d141e01842278a3f145627bc52a80f50852190466d412b8872141c172810f0b3e02840df85010a5e097c63a85030be607740958a3483bb141c08780a10a060774095c3a5025618fa0eec50114ae07742bf89f28b2315dc2c845f385ca167c2978c75037e028404c459f8a5e150a2bfc48101ea079c31e863a8a5f0b940df8501190d14a60d1803300e90b9617280e10a5215fc1724529939e1a74297804f0a0e319c29441dd83ba295a2a1c0e1139914be01d806b0a0e140c61445298226322221cca3d00c10b962a1852f14390af60368c1e83bb113c53d412b993e0582077c039009e319a02ec01100b9019e0508065809e019201fc03f00cd038607085f3193a03bc2f982bd01c103be2f9867901c3140c077806f05ca03bc03785f301c2140c0958a17038a10e2095c59f01c2286450a817d0a0603bc61b82d30be61b4425b84af0256283c21e8a21192a1f946408c8c825717cc28081dc81df17cc281812b00d603bc0108ca7025631dc2948a0f0da2280c2278a0a8a53182c2f9412b8b3e17cc0708501142a28640be852900da31f40e28193032a097c130812b192114a607085f30a0214a450b81dd839a097c1308263040e19dc0ee42bd83920af233cc5010392098410980e11435190e6658c8b04d608922cfc5f301c212ec2578501037e097c130826b0b3e08922f9c0e10be6190c08b8a2e85cb03bc01182e48be715fc070852e8aff31dc091811913fd14be08c8a10857b141c28182bc8a53038403042bd80d6322407780150162026404e8112823f31bc29b40e1857a038408f85430a52283c64e857f0be6140c25b84af0a022004408880f08de060c227846b101a14bc61b843c8aff0af42a18529193a283c08f80e101be140c25b84af0a02200c51f817d1022203c237880d087a15fc64c4677890a120211bc053144d047e15e80e10a06047c33c8a5f0cf619dc4018237149d200e0e2818e8cf732745208a5f0a0612dc2578505056210a421e89a5128e20340bd867b0302113c0c18a5d10da32040da467b949e071451d46798c16047e15e811f14b119de2818a5a8be705f450042bd8be606f408f82bc8be717cc0df850104be09ac63a80e10a0619dc0528c79147a02645248a0f00da19ec2278a3e8cef17cc0708a3d141e06fc280825f04d631d4281867714c630dc0528a65013201b433d844f14a119de2f981bf0a02097c1358c7501c2140c25b84af056228f4507843d085219e466d45f3823e02940708503147a283c33b8a6b00aa30dc53685f3013206ec11b8a528be7140c03685f30cf519de5078a470a0612dc2578501056210a421e86770cf226944a389a9013211ac0dd89a714a607840c1886c8f3715f42c5c6070b1515ee03681bb01310b8e03782e2824307a404c40e181c2048406f857b194a27f22bdc1151461150e08f857a81c3047c0708543193a15ee08a8a2e8a87038415884b7095e14a4507843d022a03945168a29085205f44014529823e045429481cd145d038608f80e1037a0af606f8501022a27f4517821f04c106a61ca82a881c3047c08a80e1146628bc0df8c7881c328f45078121057a038407281150af618142a180df0a0e0b4c4ab81a900e200a403b82d5021e1e6a15ec2b10a0614041f6835107d227ac13a827b146e29cc53c82bc946f140c61949eb8a0614041f6835107d20adc15f82cb085229324abc2b1096e12bc51e843d146628dc514844f12ad06a651581a913d529e616583fd14f129361fe8a4c99b7029404c4a3d8a0228f24abc42912ad06a60dd81a88243048408a8a3498f301bc28180a519be0b9221cc193004a0b920eec17d03ba10e463c418f80da064c00b850500da063c0c98099026a336a66fc019013114a6280852899bb065c01e4cdb813e06e2513c43b058901863688061144d0b7622782dc929311ac3684237889e08dc4a445f3889e294a2adc6090be612a22a4c5490ab5)) (q (ReplayFast.packedGroup 6 0x5c4e0861d02b62eea331c66317b9138627f86631a5213845f686198c321876048861c8c33186430b80530016005c0ad863102962ed25f6c67317bb2ddc310c62d0c420e143144b7780aa014418f83768ce718b4313838b0c41198e2718d3e8c3b111418a44ff9a52014c27f86630ce62f7430b817d17da127c69544e189c208ac30e84431a55187630b8d330c3919ce27f862d070a1882331c05500a2013c56c8aa906ae2b5a27fcd2909cb014402a83730c5113866948d4100a201541b9805317ee2fc45bb8bd306ae13fc27084e50ce6198c0b1864c9a8313fc64c8d3f89be0faa69ec04f155934ee00a800b01a1313e2818091062234d46274d399a6a143269bc3430a1934d6048831508ba0c422ffc5ff0a2d184e28985ff8bfe184a0aec00b002e1184232815c9a5313f46944d3382c618ca698c2f90a1934be1e1850c8413082430e4d2d8c66188415a86289a57024418a4d2981220c540058017088a056c027849f0c2e349c5dc8ab902f22b12693c053009e2afc5e2817f17652ee60be817b17713496005801702b5348e67c8a3e9a430c6462b83f10b4e16e2674c09119d1347e22e89568007000c0b34d1d825a059a68dc4eb0a41346602482aa81ab041406a4d17854a011c2124d1586120262689c10f140202c46314d1185160b82687c395194134362e984508b67174c2d94d0b80a605cc00e80989a1317ec2e384169a0f139c28f4d05863e129e27884c2840b129c1024d03852e3406203841699ff13ac12b852299fb0c9c1d98a5906f533ee14a841683eb0f540fa84a509461144307851283eb0f540fa83a699f30e2c14b8a4e99ef101420b82eb19eb166c2e64cf389e20dc252bc40714ae11421d3c3d5074d33c62348cef88121142676c465010606d2675c0450119197655f8bcb05922f3232bcbc3179e113c5ea45c98b9217a232ac6550cba195a407c4e7101d33a6249831499cf0e6464c4655847a1952672cc0d0a29338e233852499c316941994b3388b61432594cb33165203d45744cbd877a32f232ac23b0ca9337e034806d036a06c42318ca4994f01a403681e7194d32d6034806b19691976123865c999f0f141ca8a46999b094c6074ccb829233062038418997b01bc03583df076d32d61e4810e99670b541d34455830611522fbc06f00d60efc659401b80d2006c006806b0bee042a659c321077132c6285810e995f00a402b4ca788be06d2652c00d003a056a650c3e10801327e19383b89933138c27f4c95812a023c0f84c91838604ec0b94c87837a321a645c0450111050609f81410985321e09981728a4f04b42934c85893e0c4a0afc15f0bf131e660c84f698db01446364c77891231d629886008b4316842eb4c6d80aa0dca633c04701a1318622782d898bb06fc0f64c4980da071404c4c478096108c0ad4c378096009a614c4ef098504ae0eb812b0309307e0978197030d037605b80dc97cf0d8416245b587e216ec2de855f0bfa0cd425184f483eb16d430985b30ba611ac22884a10a2507be0fa809303dd29ee1e78083022529e64508247109529ce44a8247107d29b6202841894d717043094a65878a1432531c3c50691297e19383b481ab02c407440cf81aa003c0674a5d86420d2252dc39b14a129661428c3494af105c52ac5c90bad0abe281850c854f0a9c00982ae94a7027c04442f7808a0bdc13f82a894a30efc190834a949f157c2e38417094a0cca526c4c70a192926278837a948f0c7c1a54a418542109251fc5bb07e128f62fd84f8947703241a64a35881e10340134a33871a0cd405f811294630c841d9412183c20482517c1e704e128b62cc85b2945704d40c64a2989ea17f42eb43a9875216c42fe84f8944f101c22b4a2186360eb250ec1c504c1286e007815494330f3c624809900d2043a50bc27d0581285602280869423011c0ad457d8a8a15f2507c2b9023e016a505c4c702b5280e174803500f128061e4811293ff0b241658be693fb06fc13589c093e700e404349ef8382125c23f49eb816e03a24f1c46506092786049848093bb13a429040a1814200fa4ecc327077a0f741d949d784fa0db416040bb81d203ac05d83b293a70ffc28649cf8382333a4e6c3cb1397132428649c9879a14324e3c289050e130a4e2c2810551270e18f834882cb04b466c8c8502c927060528cb2937f13a41f085229377333403b4569808e15a24dbc1c1092a07c224ec49d0a1926a622f81b6934f06fc66d454f8a9e151a303c0290c0d269607e80310336181a4b6c4990a192586262850c835f06bc2864957879614324a3c4e90a3d21a621182ac8d6b16b41d3460d84fa0aaa304c09f05fa0222303c075197a061a0eec197025e0772140c2830502130a302c4e907c2147a01dc03b06f117fe2e083f08bef03442fac3cd021d089e18d82930665030e11d80c28447088c25a82268be325844b645ed80aa336a2f1c0e10d69178602381548bbf024c63645dd80a2327a2ecc5ff0be917462ff85d08b5317fc2d445838bfe160a2e4c5ff0b9116563048594801317dc00445538bee154a2a7c5f70a9d149e30285268b8718142ee45898c0a16222e0c5c30b8116d62e185b48b4b170c2d2459b8b86166a2c3c5c30b0d174e2f685d88b9f17b42e945998bda16622c2c5ed0b09172e2f685ca8953183425445b78c1a) (q (ReplayFast.packedGroup 6 0x58605683d118da01540288b2316aa0d54314415d815a199c33083d10a1a100469a40ad815a058419d815d14960b241658ad1155e0fec5ff4ad182ba292c19d82c905962b44538ca8b14e12b4616582c901c201442868a7716f62a2608b8baa94970cec525805100aa2dfc08b8bb094ef024417d8bdd062505960bd8164949705741668161015a0cec52583fb14ee038402a8a8914de25b2544c0e1151625b253bc15d059a015453b8a8917512b0661781f095130154028811716f129de048831302c202b419d815d14960fec0708a8b05f61432525c0e1012201546028a77059a2ff45448a4a956f057c5024aaf8032002c1a389df878e0aa20aec161015a0cec4ef815d156e2b04557452d8a5a15aa560ca95151602441898bdd18552abe028804f155e013c02a8051058e2aee552811715612ade0488313152a0fec02789db12d92ad60058a531567117c286415d82c202b419d89df156a05744e8c055009e276c4ea82c713a10576028804f02ba2a9c322c117156505760ae8307152a2adc615804f00aa2aec0298ac1012e024400b8465060207c40c68a8515922a340bc8644956f014402782c7155f2a8c505c117155d057654a800b002e05745058c2a956b0584056833b13be2a5417d8a8b18552a5602a805109721404257850306ee0fb2546c19b03462ada545c0190016132426382ac93bf01540278ad915ae0b1c56889df1513006400582f9068e0aa24efc04f00aa2b5c56c82c715a219dc4ef8a5b8122292e4b6850d05f60c4a19dc161009e0cec1fe8ab500a2013c08b8aa8938333743054667802a002c3334957802a002c4e580d08ccf1324068466180a6013c00c8653946e169e02e864086bb198411d8666867705840568653059234ec264839507360f1419d80e106fa0ff431b8629099e13d42fc85a706ba0c7431583b30a1a024424c82f30625194e0b080ad07fa194c5d683451a75194e0288d3b068a045c5be464f86261184226461987960c42104c2c90122014c5ec8315093e08244ff45b581220c420b0c5b50c5902b60278055015a2a444fd8b570976024430c83fd07f62d541668b4f0ca618a41c483810c6e189c52d8a4b02c20154596864f1669194e0278055166a0fec4fd84bb0032002c66783dd0552292c17e8b2d0c9f042c4ab8aee8c3316d4056804f00aa2a440298b4101220c5424f8209169102b632982c9015a27e402784bb164108260be864e815b194c16482cb015a270402a805300a20fec1fe8b5116862c94696861914a20d2c1f684b3097a130421e851d169a08a41044a4b812200540768a0102c325b40b0461980a621a430c861693830144593811716711876048801900160c4c155843f1a5902b64fc804f0976014c02880190016333c4e08b5b168a2c9c5a981a910d218741788b3d19b227645ac802d025a14e45bb827b166202b429549c1999e0f744fc804f0976006400583fd16a22cdc30e82a905fa2ddc579810b165e255e07a86148ca7013c54a865312ae13841cc8a93058e270454749578ca6013c54a85b5009e255c1638a8f0c5a270602789b90976006400583dd199e18741548a8d16ee04545454957809e2a4c1fe804f152612ec4ab4653809e2a5432984e10c420e7c5494653809e0144544865307fa2a4a33ac4a90bf1194e1ab86288b6b013c1f7865309c2270433a85b51526255e04883111a6a013c4dc8d328b6b0fbc2da467587de138402a805106fa0e441c583850cde19d41b98a8107d229442dac4e117da16d432989c109c2292c048804f002a276c55e83111a6a255c6334c4f89f618da33fc01500160f2c1e780d28b6b024418a89c109c216d41d084c906870d0c4b645b58122194c18a849f09c219fc2da8391071619ba2dac053009e2b0c56581790b6919fe0488311079619fa5edc44d0896102c212449b812e024424d844d08c607c2595c3b118c5194e695865309c2292e1d083430cff13244e08d388ca72f6c1658b2b01220c545ed82cb059234ac2708053002e313c33f8a4b1802194c508c423142130066748c00989f014c00b843f1422194e3298beb97d605ec0bf849f178d2fae5da817d093e2eea525c2cb0592270404880530852292c6a08bd897b713845f684e1012201540298bdb062a127c6278bea9a830c4469a8d309a67255c1d04d2b89c202446958315062234cc1be839107160e1433786751a7f0f2c5234d3380a601545a0849f1692313e0be8c4e9a57270416489f91641313e3298b2b988213ea4fcc0190016132426382ad13f12c860488311062a349c0288b2101220c4469a80150a1a313c08e83cf01da2caa694cadf022e2b6a693c2f912d934964b6831490d3006400588688c972ee469345b58ca616d43254b8b884634922a7c0fd0a9d2c065808b8b01f22c22580c0fd01e62c025fbc3c116ed2fc6265851297db0e4431b4bdd8032002c22e845b05552dde00a8c2101d92a062748b7694ff0efc28649c1809e140428183e90ced19ce3398a8101f22aaa339c0fd01e629fa2a7c0770a9e0312000c0070002283a332c1e704e5198e11d86648afb15f403b461d8032002c21082ac8c332d0c0bd8b3a89ff05e40bd8aca89c3138427f8d290c32198c33946198c2e1864029804f1586025c005801713821874565815b02f22af230cc6170c3205ec0be80970016) (ReplayFast.packedGroup 6 0x14ac1fe861d06b20b9c5cb8b9d01522c2a293c0c502ba13f41be8527187e313a0d4c15d018a13f4146837d010a02b405f8019001618dc696863306a2133427a85fb0c06157c2e085270a5606a431382f113b23324315452786fa0fe431644e1809e158224cc49909c113962438634893714d428943f7876203b21eec217041a130a159c15508490826330809109fa127c24d8315089a05ee1ff8a4c815302a465685390a8a00ac00a817b00ee03c407c8b8b01d22e120d6ca8b035905ee096817b19b214dc64785270566059a0aec3dd010a0b241658a89010a08241ee83f702ba0b2c1648a7101c229dc615415d810a0b2c1648a7101c22ffc53b815c8413021410483f787a20d6427242098412138431b4209810a0f7416582c914e203840488311062a0fdc693820887ef024418a8485015a0f7404282c90596014c24f83f713fe2f646008cad085214dc2e1812502462adc23943f7810a0f7416584fb0c0617040488311062a02b405f82f90bc6291c3148359022e0fda2f1c05310d22fac30b454f8b820fe20c6c62100aa014400c800b06e606341548a5115020fa21eec0ad0a9e0f74042418d80aa01441b98d3f07a213840c6838b071e19f21eec357058e02fc02a8051009e18a41b983d1152a191466783dd141600640058a8b035a29dc2f18b770551191631684e117d9178e05f804f0ce6042c30a454f809e1912295cccf0c51031602780c500a22a8408b8aac835b29dc04882fd062205760ae850c818b02b4062808505920b2c0278543012e0244029852b17de29845e58cd9195a2ef45f18cbf093e06b44e983148a5702b401580c500ae013c2a182f51716192a17aca771516024424f8d310625031617a80c489330d6431442f5810a0b2c02882f51746045c5ba42f5815a014454585390a8a021401582cb012229dc29583110c5a0b9c17e849905ea0f442708c41189d12665b0849915f114ae027854313a50bd608b81251749031604282c900a22dc408b8b9e810b015417a8ba1010a03145cd428f87920c42062c05500a22d9409189fd174d0216056805505ea14ac00a80c501e202140748b00810b02b429582f500aa03140788053172a32b429f856f02fa02440058085032a09140eb40c580aa01445b280a900a62e5465685370a7215342a2802b018a0cbc2a78ba905260a3c03b834316122e640d585271721153e02a801900160aa417382fd00ee2c22256c24f156d0bd608b805100aa046c5c0811516be2824056804f0c7e02fc2568c2b07f60bd433881130c2912b602880551412013c31f8091062234d418a8bf712d90d5617f896c85eb03c400a8055015a14ac17a8b0101da0ef407e8b1506aa29dc58c82cd0c9e2c6a1aac05513e20d5217ac0f301e20154027863f012200540058087078e0bf42a780ed05ea29bc4ed42f58122002c04382f5078e0154027863f059a178c2568a7507fa0eca2f1c0910016021c1e389da8a9f0154027863f143e276a295c055009e014455d449981fa01da1a1c1310a55063633683910cdd057600c800b078a277a018c0310a9d056625e834c815b015402780ad02b205740c684991a6a27b44dc83431522013c02a863f13a10d0e2f18091062213f41a183a1073e27561e5831f069912660c68159015a015402789d513da2ac427e85e307fe26e424c49ed93aa063469e49db8a1a19c60488301156a0c4a2f1c3d100aa01440278019002a12e425785030a5e28dc632837b06b2178c33849b9809e005400584c901a226e24abcc75090d199e028804f0a5e26f41ff84fd09331264286418d831a056433389db07fe038402a895713f614324abc0e112ad276e0c680e102b227544ed805506862cd24edc18d00aa2e824eac11b0159274600a800b1a6e0342333c667031a02b402a8051024a2dca333c1590c9f13f424cc0910932193a03cc1a300f117ae2c286370c0213ea1a1c09106860c520c6c2c9015a0574092818c8687199c27e834307410636028811b16c505760ac800b003206341558421009e0aa41a284bb068205720c6c159002a002c2f5804f09760be40c6465b8a8614320c6ca7702bb2a2c286415982b2006400a800b02ba0f1c1e483c50552196c069818c8cff133c27c465b802a002c0698055009e196c54882cd169d196e16582c7151d05760ac80ad07a231b4048831105f20574310818d80aa013c5498b5505922d420aec159012219fc188415982b202b40ae816187a210020aec0e107a231b40488055062a18840ae8a7512d905761e88c6d0c42024418a80e1059229c44b6415982ba02b41e88c6d012e024402a8051009e002c00b81610c86276c5658ad5154e0d644b6831313a21194180865b031a056454349d1809e276c0c7c6430a190586056816102ba063a1aac04f0c7e14320c7c3d100a200540c7866712da3194506418f87a231b404b809100aa0144027800b002e0c4c0c7863f13aa2b2455283550a1a1194180865b031a0564542418f81220c4c1e88c6d009e0d4c163818f13a22b1c027863d18da025c00580170a1a1194180865b031a2a0c0acc1591519063e04b804f002e2a2c53b8a1105fa06e432d850d031e27b431d433b98ea28120b0c055009e12ec19d415d80aa013c330815d02c20cee54889b915260b1c52d8a8e82c30574330816105920b2c4fc8a5b16a1)))) (q (q (ReplayFast.packedGroup 6 0x25ea4cfc2410cd1260e4c18381133d22ce16a88b291fb0e4436048eb91fa0f544754a9b951e1b5254ac6c1070a1b1a548c39f06912a3e36583870d8d2a361c383910df124be18f892e95171bf41c4871c91c30b544704a8998660c12543c4c716652a0e13f82e092d711ac5f841f585aa07d2470c3d311c225aa540cc77140929de18f8397069129d62368486875b0f6c28940df81be0eb2538c46118411e5613f82de8b630c7c3ca45a98b5216c24f8c24113e129be22e89608f2b0e5c3ca4a37946e22c2209c4ef0826130a259c4bd096605b421e4a61983213d22ebc5d713f113b627684c28517116c1454a0998f23402307c9f90c1e28ea414ca091051296e5258d0094ab0a5c6818a4b99c21732456c8ad0486209a42cc24110b128ee23784d30a2521661238858946f090c41648b39152090c410485b91660904123885a916720bc12188b2903b0c1c171476d903a092c3b64a3384961d8a514c3d70a25287e2db85f8942307dc26d84a8941b17041eb83f094170c9c6794a09848622ba4edc9db1165281e64d882e93ff137c28f49fd899a13da4fdc7570ed90a2e0128013051527e6204846f08a127ce125881a8eaf091c3ab484f848e213a4f8c24710ad0ace25983b485170a2c13f82b293db0aa421249df8086021a4edc46f1159274604f80868c8b293c32249bd853630ea4dcc28505c1005618d8014930b124c28f498187960bc41a48323064230ca4bec38909e924be28084e90985177e49785de929f0f2c1518a3a925f090411d89208cd3002c33448e18b5e28fa3ccc38d0f3213ea44dc23b125d225606f810e90d30e341c78984901b134427b47c78046004c0684799879e17ec2af8a32802b102426680148f2b138c1b844598812134c22c47918b4a17323bbc5b3075919c646b867111b5192e2668a2919e1184632586108ecf0e341c7898081db02dc076469384921f1a347c5fb09ed19c633888e08baf132c28bc5170bad19f62ea86758bce121a339c4d308da144a338c8dd03ea2362337c0c10d350e9e18d83a68cdb22a445388ab116222cc330c31b074e132c33045b98b5a16e2333c01302b5198662584f68bb307940dc44598bb211620afc15f09f1197e15a842a88b3102423784588c2f0a5c61e45eb8c2e17aa327c46b18d519360a984248c9717f450245d98bb2175a322c5fb18a518e6005865e8c6f295420c46158996306a122c615048918d644e823f0ef118ce0498193004203a2318c4df0a4518b61c5838d06fe25f2315c38b06fe1be2314c23b0d19189e4a7846f12a91896312824904761e62312c895047e1dca310c6190c3b08ec12487948c331db411f88908c2f092464946158482092411d87908bc7132c2688888848b178c12282390ec917ae44d823f0eed178e3b3823f1115177e45182391119170e1c686d48b6b1da411f888c8b0b0f246894549852a33da027c069009d07d623581f48a6b1324682452f814a321224cc0a5197d04f609e84988a5702dc06c4527813a177a28bc5fd09ed1396099817089c3095c68d449b837a05da24cc20f02e9123e09981748917271c61a4481891a31d427d4003813e022a000c00100050ffe28e83e882d304c40b4435b87c6297a1acc23b04721afa023c04701a50be6349868f071e1a62027c04f01360e9217ac09b13e50ab620980268413132c24d41ad886a30d20c6c13b101903161d883e8815b02dc63f408587922aca03cc0af0422036200cc4cd080a342427b40158cea13da005c09100a6014402780ad010a002c297801500320b2c01582c916da2dec0d682f515f62dbc0be80c5062233a41738b8308522e2c5b480790a923472062c01500160214056805100320b2c1648b7b009e14bc0d68afb017e2d9c07e8a010c290066028804f0a5e02fc0298aa7153a0b1c5518a7705ea2a7c0c6801918da2aa41a98b8b153605e4326401980a2013c4de852f18550056028804f0016021400c80151532024418882c9018a0144027852f0122349402882f916c5005600c800b010a005416480c50b6a08240628051009e14bc28583c116ee0be408a8b5c84130144027852f1a71005600c80910622002c028804f137a00642978d35002a0f045bb8115152d00560278051137a00520aec3cf02250066005808500320b2406283ff07fa0144027852f0a1a29dc5b1811b16f903160288a8b140d0066005866701890056297850c801702b4042801902ba031405f809100160054104400b80160214164801902ba0ff408b8125175906a604b848f0901005627e83a1063e18641a6400b803205740628085015a06a41048c31017e0244027801500160c7c1a683cd07960efc30a80ed010e19ca104c499073d06a60ae80c5035213f431b41a9803205741be8085015a02fc02a805309e606a43148d2d073a0d641ad83c5069a13d425984bd0c0217e421e8531181a119c289863908ee13920d4c15d06fa13ec30085850bf20b440d486390996303409281230a2d06a605680bf199e189c1498625052e18c423084c701530f1c1614019822e057406284fd051a0df402a80530032002c0d4863701520ab4434839d081610fc276843d0c2e18d427d84670c02161429882d1091605f40bf8b8e8153057406284fd051a0df405485eb05a102a60ae80ad010a031427080bf00a606b41048527199e) (ReplayFast.packedGroup 6 0x18b64488893111a28fc44744bb8476091c257c845107a0f54308434388b603bc263850d096e150c2bf842505ca09ac31d856106860f721f9cc7d13810d0e1728c65122630e404181911381010e12e80ef08b6131c1a183c91666108c2b08043020a0f7608a8430830f113c0c34343884603bc22d84c7087e0d0c084850d097212bc1d08c670c86008c057862d186a0dda1a1c25d01de131c1f980430a0e0f3c48881e70cca09c420f83dd046106ae4a2894d1276089c49f40438356010c131845b090a131c28685030c7a150c30584bb006e24540aa81950106079c171863b05ca190464b82790b3e043463281db014e0d0c2b54915821a244e0108c6487e7116c61183f31223010c529425d92ca0972455c54312d9229e25c850c90bf246c1c889148cd32ab442f46598cb2090c334486f85260bba436cacd17ca05f45e8485390de11bc436425d84ba03bc22d84c712e119b62818a8684bb097422d828f898e23aa12ec853051e097445346619156198433648a7879e010c0aa802118c62b223f4c7e91089214e147804304ba294a428c85110a50a3e22d828f084a215425b8a4c90ab0f3c419c09f0621115648883d1114e0b4c22a8855047a257a22aca050bf6175422a892b19de24b222aca050bf61754666891308aa20ca455c8ab12ea183c4b948eb8a0634ba12ec0ef08b6131c4b88962839f097424781cf013123a647583d508de23a2451c8a3047624944908929124e24b455089228c8f002c49a8646922b245448b838d12310a3e21f828e92a313bc0ff84c2922325444884935926a2ae45dc8bb295172a345454b458642229a499c39112652d0e11280b90985097e049825e91f7227c0c188fa915f099c4574b41879e2a1a147c28f0c1112b6256820883ff07f40ff422380a6025c1114609808a182259ec211098512b642a84ad108b210c237884490af08ec41f485590aa215a562c2e50a192abe19388a68d5f1abc4bd49db90e60f544384935926a2b120ffc1ff004d0a3e211828e8dfb002c32342f78dee0e3437e42af927a08ec469428f8106116c263828f05ee09fc1e682af05bd25c659989698466150a147c28f12cb03bc1e6845b098e08cc32d428f808a020c077845b098e0aa4012828f12ca06cc4b1819316660714172496583c205cc2d3850c92c7020c1f9c07b06210a3e041807b051d099e5028209156e180c12785c10c4e099c1f9491184122adc488825312bd2446489846f1221226e44d88af841222bc11d895f925a11bc49548af93b622ba4a8ca05156e17e41278251181a242c51d89088c4f189c4a8426784ce2ada49ac17f02f22afa461c3cd1812009c063834a90d324e411d88c28e4b1c944348718923f24d412085c2923b247c48e4903871a240a49ac93512ca25a41c58970926b257c1c7838d12c51c964c4899b071626ca38ec38f12690f6e36483db0d8d1c6e38d872507b61c72315c62b155d2ce639483d30e452b165e28bb9158925be100828091630124068489b913622c24a1c943129624f44a98aad127122ae4b783d512e122a61e789e2914f0f0c1d948a39156228c45488a5114e24c61ea8aac8cc308ec4948927124a1984498422380a2097c1114b37813201ec2c24b35865a0ed24c1c4f7140a260a308c61117e12cce1e4850c966301ec0f281b4965f0cac1704b27964e1c5a357c6b1071e1aba389c713071e1bfa386c38f0e192cb61c086c6964f1c0c1c08720964b101c67d46598016196222bc18105a6115a591c40708a1263616a898c964311ac63b8c528cbf11a432f46758b8e19d258dc5a518750666234819892d70f341a545b383c609ca1d5c4510b660eaa208c46b18890ab620882ac8d6718444b54637870e1aca0afc4cb02bd0ea61c383a8833b11ac31b41998332179c2e385d5198206745804b1989f6306466046b58d6a171258acce50bc92c2e040815c96130e2c69145878b0e173231bc149198217240cc41a1879a29da0ccc407091206640d08637160101861ea80608e370f541eb871a90ab11bc42a4b01880e114a57dccf90ce92be620484db08d22b660b1842c944328842d9845095af0b5417549f187162952414c9f11051213e42788a6909b213412388a495a31e4420d4a5b8536296a565c3e906e92b26086810f00820342557caaf0ded2ac655886fc8753133c1d44ac788ce0f444ff4517899a145c6784abb838e27741f3852495532aa41f84ab5851a2f6a194c3290985236e0e9848091af11ac5404671918e235c46d82d50ce12ac61c0871c955f0e143864a3f871628fa556c293071631446644aa98b8217ba553c5b70bc92a9623584d70a252a8e1498c3c953f0f441f8456388ce147a004c12f0012158c0c24a3f86360a4c54f8cc905aa157c4758a3e95430c6c16a838b153f0a4c54ec33305d616642d143a791a623fc46188ed11f60b5414983a7145b28b41754a3788d6121a4cfc011004a0aa24ccc4c7081630a2428c3d510a1265e1c6838f0df9216642c8a36923f247c1c5891892cf07dc268820a92bf257c4b34983899a23e245bc9a3063626622e1c5c3118623cc1c588de8b87260c2e18391116d260e45e838f11b1257e1c8895e9237246c1c7891692f71cb4381838b0e2d25e64cf86388c5b25e43168a8d0e2d25e64bc897b130525e64cb8999071225e24bdc383071e)) (q (ReplayFast.packedGroup 6 0x176622f81b28ba70ef41ef83b48b97072c0bb4513899a11bc28945118a060f0c4b044b5898212d41ba44bb852a121c2e48416864b101c2e585d3064a1062257c46b097609c40e88a8088a319f4228433787c62aba101c5c70abe106c1018336895b01b40e18098856f09ec15b445583f6082a20ec6390016198a194cc7509ed0c965808145030206ca0acc46302b2109216fc14103250a2e04188a884cf140454340e78786039a12fc3bf14b909461e28d0e845f07940ef80988447221448540cd809230e4066420989be147c0e6863083d327bc29241e194ce14320d2c467090d054e12c809882a306e40db81df0325026e03d85d880df01a403783048113026c04440438c5e0e44311402186360cda00dc85f1239005e00b81a50086008400d82a104660c2c0f08ca303d1006e21f801a81430c841928c628037010c0d280170042028411981e102a2054c1e6845b098e006c1178223041108be0d28979002e010c05081e102a2069411780210036054c1e6845b098e0826604834d00c6196a050c0170042010c1e6829f014107a62a183cd150d028622d84c7084606dc0dc850d1922028428182df0b4d008621f8017034a010c1198021079e07a40a9805f0a862d020f4c45b098e06e40f480650cb500860d28233002e010c22d84c7004209440a9805f0cb5069e089810f0162319a010c1a50466005c0ca804308b603c41e183c90042054c0a8805f0412069c64382e30742097a010c45b0041097e24a891f17c22fd45e88b17159a2fe4098844f0c0d09460f0845b036e01b4263841d0cca330c28640218042089e2078664841306d4316819283c3116c0db81b9084a07842078192839f13c4194409791b233244734021836e06e40f08192802f069442c8021002e0df40d2845b098e073c59980970972298a0e7c017034a20840e741ed847220520e7c5df071e213a010c725004106ae3f783910fed00860d2801706fa0824010891f06920c7c2f88241153500860d280170412010c48f810f054a0a7c035837d0cb2230c0108c62812f31a44b4403d8c7600f421c4017898e116c00b8209034a2ccc04b82e512e2097c651409788b6131c59984b7084a089c3368b32802f198421f81ab04120694021845b03da0a84182806f051626041858a8906420d344a780c706f208cc1cf81cf002e014c04b81550c8d073e22d84c7004e103c212860b093e124c2f081ce83db069442c81ed048606ac0d284af04ce14445a241ed8412189c0d581a5095e0c841a4834d073e032406385f70cb2131c25683d1168a0a2c013840f0c16115412881ec895f12bc1218829048e22b442285d6895f12bc42884ac8c4f069442c81ab051a069441f8627168a0f4445746278d5a090c257c4ad095e093c635885307aa189a113c22715891ab662985fb0d5a1fa4422c829109a091c459483f834a314c14682d3104217ec3f4c5950fd2165411d82eb11491fa617589228ccb116c332466d98d20fca0d5c1ab0cc1182e28187e8833f182c5ef8b13033e2eea330c1a510b5182e305819703462c42305cb0d03362eda128c251049e20c2257c4af107d06ae41082090086069430581ab0cda19823f4c1ff094d198621f845b098e19841698305084631a44b683f38c760b941f9857e8357131c0d282090356140c4b641ed98d6090c42287e90476281a04bc091012e07b2410c2410472090c40a4725841219b2305c1a5044e082426382e5093914461e8889a81cf039c59a44a7864e129a133c28b05c108261e683c90412069448f4209834a0f0c1e683c9079e06ae21f885b114606ac42c82670a22082225dc24d181d089e12f8c5c834b010c22d81a50792089a0d2c043034a116c1e68226807b31f401e819b0c15089e26383a6834b010c22d84c7034a12ec286822703ce323417245e1826a0642113c10f0226244c2f042098412089a25dc1a50086116c25d81e702a221c40da462d81260c4225dc1a508b2319c0d284590786010c631810a88b3008450d43dd933a26344d041a58086116c26381a5074f1434663810e844f089c539420984120f5425d862d047a20821a1c343126e0e3c4a04343871a24ca113cc530bf6157c11e886510c22174113886a83f30b7c206827f084906ae0d583431362254c43981f911e50d0e3138c6a83570e9c6298c6b0bf2303462c83d511d2091c42941a58086069439285c308b615841e183cf087e06ac1a141f9916e26444d789a3030607e41ee4343848e215a0d5c5c309760d0a0d2c043034a116c2b083c3079e116427d85fb0abe06ac334c23d147111664cd84591365069624983a108b6010c2b083c3079e10fc334862717822c7c0d2883f0476208a334c855074f19a412383a711bd215642a824d10cd215655b8863181d1996008802513d90d0e1a188ed0476252a2b0c1e7037111664da8989132a2a844d643dd85aa116212ec2310cc9010e12e80ef08b6131c02183cd0a1a12dc1ee84251482011417285610afe09ac31d83f3036622440e2891313e91586332852701110f76263845b00860f3428680ef07ba12e41e6810508460d321eec3dd0ac10d0e33483d5047a250a021c25d00860d0c1e488549123079c446c1b310e309c40e2819290cf127c13846af8b86091c3574863897623a2313c627047608f4411466990c621c443389db0cd1) (q (ReplayFast.packedGroup 6 0x12c571817d06ce0004048808f0966279c4f284f106be2bd41b4836315e60b2c016805b15c200bc092813701ba2bb2025c4b300a20362000c05700022bbc0258427058a014c02ac35f15e9014e1b68d288097012c5788af700022bbc02a88a518922b94227805315c604c40b48cb714fa05f42598ca90aae15742aa858b0aee062c238848506260b9c16d83a301ca22ba025c04b15d60004577867b02462b6c1b5828513ce279409c8125896603641088ae880970004577828500aa32dc53e816900a62b8c0be8c4915ca0b0452c842705e232a45768c8f005e14dc2c082cd15e60d943928adb024a2bd2000c4b30002081c451851a8003014c571812d196e29f40b4817d00020b2457682cb15e60594570804b15bd04b6214805715ed014e02981c315ca072c57b816913ce27940968aef087608dc61a8a5905122bc42278133091e073c09e8ae882672b940e88cb714fa2b840d8817f037504b6096888b00a6070c57281cb15ee113c09681c915d605a40e8816b026607741348ade82d732dc53e817f15c204ce0998c46825b32dc53e8aed059204b402981c315ca05a40e8816b091e2194570416b843e2b7a096c0530396070c0e48aeb02d232dc53e8427086605ac0de8af105e22bb40178277059204b450741bd95ee2b940e88cb714fa113c096880b05922bb46238ae1036206ee0cb87e6825b32dc53e84b313ce27940bf8ae115d2311c576854115e604b40de405380a605a465b8a7d144a2bc40dd817f15c22ba464b84e504322bac0dec12315b506ee02984ad01322b9402b8af7089e19420b4cae7037606f40b48ae2837b06f421d8d0a82d3127c0dd89e513ce10dc02b8af700aa15ec57288b30a5e0b9c0f7813103e206fc4338aeb05e60bec5788aed089e09e416c858d0b1e15642b285ab02d2062c1298474837707bc4f389e515de015c24f8af7062622cc13d88b705ce32dc53e81bb15ca219c17982fb15e22bb422782c905b21e6c15c427b84f609dc4358af0886f0c4c4598c2e83df10dc5718427088e273c57b842915de296424f852f184e07bc45989e2888f127c21b8ae3084e17b44db8af708522bbc613844714b214bc4598461060917b621b8ae303be109c02b8af708522bbc2f6801f186910de21381bd190e324424f81f1036e118c22343678966036a1afc11b15bd00b60168058825b036c06c835f06ce2cf202bc649014629f44618ae709262ba421b8ae302fa1a8c213843515de1bf457984fd089a00041648aed08462b840968167191e14dc02b46fd886a2bbc2138649014629f44618ae715d210dc571817d11ce0002351c649014629f44618ae709262ba421b8ae302fa1a8c473844b09fa2bca21bc093086e05dc10c8d288c932b7c249864915e60c541fe811b15e919264618ae710e2019453e8adf11ce192437e8099039a0464575487191d221c457148e9839610dc68548e7859a0b2c5768aef04fa06b2461c49313ce279405281c1062622cc45bc0a5158122ce18983c7062922be6318adc896712cc69448a5914a2baa456c3fd07cd22a627e839c914b046456f44b3816e2b7408a8ade882707f425984129147045c56f458182fa016a2a0c277058e109c15c85810a82226e017805891170bc45784885892e0c52439c3c5069921ae435831290cb06c40cb817f0fc5087e08b811915b6087c575451b81b22b6a140c9c7058103761408c3680a30864574404b8096279c4f2811b0232045c08a8af515d62b6c56e83fd06c6014403580b707d60f9c06e851b075e086c09b886490e305e40be8ae1197229f2178c2f1150521ae1788aec90cf279c4f2850c90cb0a04013418584760612431c46317b50bde4bd82f7132e0e443874839906a08f4121888a838f071c59446b1847620e2337c66f0e311a26358868901821aa241ac241048e08ec41a435986b21b6c12086bc90c30124069466f8cde1b5a17fc09f05fe0c42276c31f09d90cd618c8383066917d6034806b0be9217e1e482c290bb01a403689a890b70f4467f485988ca308242bc07305dd0eee19383ba84030094011820090ab117c4b04853879a099a428c4631499193623182a50c9902760db809d010d213e1f18946909b1b141c786c0856f08bc138411f823e0ada3bbcc83082d0bf617e8a148e371c6c59c872e845313bc11443ab87560b5460e84a50eed0eae16a83aa908b136c56c483f88d2121a414c07b03710c960e883248fd313244e4472586c219ea112c4c9044a2d0c29a80da8d6b293c51e46ad8d9608ec37342a187960a841a446458526191222ac16308a914b608e811515310536097802d032e05fc0eb852d0299188e02b817f0c4519f6264850314fd02261ea8bf0807300e4044466589962822331c31b080e0a6c20b82d50d691986681838f14c1196e66783c5072a191e02483488c730c7465941c7838e18e432343b5816202d41da465988da134c62241c781fa191a07cc1c7032503ce32c80f901e62c1a32ccaff01fa2e22323cb0501e62bf231cc0f9170d0ca6194848c80af00b402b462f805201d2313c3c51395188e66b81d680af05fc02b4431991210c224ec49d0c170294189460786ae0e4a2fbc02900b117c611d8846825704bc0cb812a83bb2b9c57081dd15c91786012802312dd05c636586c707ae1b5a09dc13b038605c22efc0b701b5) (ReplayFast.packedGroup 6 0xf7c248425b84b611ec68d4645853e1912387c2470ae11c36413823d11311c2e123823b10851bf63b387148be3091c2f8418b83161fe237cc093142907c605281f08c8b102c15286448def150c31341b593be06d236ec30b013111561de850c87730c841df845501620ee235ac6b50476091c3f043bb955e27ac1dd46b58fda08f43ef4695847e092c3f046478992140c19084c2807b169c01e464589920f4c32244b38c8e0d2a1b3c4cb0d290aae1b38395055612ca351c6c507061b1a34ec723070e1cba34dc2d306ed1a5e1e286968d330e542594697872a100234ac3d518850d3e1e18a5e82d30d3c0418168864b11ac19240df879e037a328c6510f4919d60a0819088ef203c22442b9870e0ae20c1c18316010ed623b884e84430ed4110466b8dba08ec36046638caa054a179c3df05e60dda1a7c3cd06960d3c19182ab008a044a317c4a504e20964317465f846209ca104c9ff041211fa28dc4bd0982146a13dc27b0131196e12487aa8ca31ecc1c187a6883b1074124824b103110763b482470ea50ab620e82ac8c93107451240dd883a037215bc41d056d191620e89508c6b107451a422f883a08ba0a9c41d02a518c620e8d1483ff10740ff462f883a2cda0f5c41d03d516ce20e85b28c5710746244121883a04822ffc41d14310e9620e83a48bdb10744d345d9883a336a0f1c41d03c5026620e8098804f107401343d3883a3022054c46501510ae61e982b886f70f7c2e98b2f076d039e1f1832719fe137c073833701b226e41bd459388ca0b0a252c3bd0b25128e2528122894311944b0435b8536293c2dd85e707e22b1c243411185360d6c25084a31496105a06fc0830516044416980de8ba30e6465045bf88ca020c0db43258a620c9424445b985360b543318ac714ad16b61e88d068b530a9468b834c8b330efc1cd85928b2f0f7c28f459387be100206dc0af01b51636204865e8b170fc4243856387a2158a2c3c3c505850ca60e883288b03118c3f4457b870630ea2bbc17f158515c63af8249105515961e6834e8ac3173c422455d82c6259a2acc2d50bad09be64e82e4808f011c4308424832f13dc2fd85d504de065c229430386062852296c52d1556045c54b455787fa0c3a0ecc249048e07622a7c32706e9150634b80c10da5042e08581130786318a297ca8b0e0514762028cfa8a370a0421e45098d821b2c1c586c489db0e5c02b44e58812211225fc7cb071e1ed206bc0230026034a05ec4bf097a035c05e44b3863e298a256c7170d32030436a44a783e606c2248cd11076511d631a823b04921e72238c39110f1115607483b8888f132468f420789a6081a21dc3811419016e1e6805a886f13545144433899213b2214c0a511090bfe1fd82fe8833065441c403d991a00f21ffc1e70bb10fa622f856086ef0efc5184367863e196a17ec09f05f90d9622f889086c7096455d435f8a06129a0eec1dd164d088606580cf0092097a10ec02301b2087411089c68337066c31742ad8192031c156435d839205da1adc29b071a1ad2167c587059d01e61cb807910210bb61eb85fe85b7117c3f440ad89c60f8c1ad8631015a33f216cc4dd056a10140b1842e8593136c22a42bb88ee138215cca230cfd0a8e28087e882cf117c0f381670ac107be23681ee850b117433e428382da050a13dc09f140109de23287e884df31dc27b409181220aaa134c3c9080108de2028844843f255c27a4219871e1912108c0c10671081e204846f0859081623586751a0107be58a848683bb07741c4870c83bb1bdc1c186f8839718ac558870e83870f2c1a441bd845606ee12b826e80f30c7c523834900920aac011828304fa0ddc63f80d900f20b9429a41a98bd21744422416b870e19fa0b4c3cd0225059e0ab815b08be334a062c3630bbd002e24981670992142400581cd0a3a05a40878113016201ac0b58d15018a22c4182416b82ce131c26284c90a1205a4089810f054e02c46338bda82cf002c0b3851d02d2043c089869d02d614320c5c23b100d002e28e8169021e044c34e818b049a119c005418b82d214740d489608017002c1ae8c0f0cd505ae24889e082d30f0c1e483fe82cf14741d2806b021e32d41e183e882cb1a5438880c10d9d04f6552813399563402086c10f0082043207dc45f0cf903de02089d080b703dc39c805b0d360e5c12488e480b70f2c38587050e6e0efc1e2805b06fa0d44394871b0e660c7431c85a918ad016e1a8873701ee0efc1e2837d0e5e03ec22087290e361cc414a805a81f723844d640f78d3603dc11f895c81ef1a6c07b80fb05aa04ca07bc69b01ee03ee1e5824911a903de07d80f702670efc12488ee81f70f1412488f481ef0df407b82ed01f6128c27a86030202153a07dc10101f60fe42dc8c1281ef165c2c985990bfa16b42df84f507f203dc2518c1282630db4557412d8b8e15c41028418824b0f2c53741238536105a072c257137d024601180130195020600b844a80b70b54516863880af0c7c150405588c61092029c28d05a60a2a028c3831379012e1e68a90805b0f3404082a30609001e13c8c60800334a400080a506ce001c577836d00a9001e573804b15c632dc53e817d06ce0d44016853718de323c028812d02ce001c15d405186ce32dc53e82cb15e60d8c02a402d8966036465b8a7d15ce))))) (q (q (q (ReplayFast.packedGroup 6 0x134402e80ff020623443f088c109ea0a4c2fd855f0a820ce2081c0ff020609243bc81f709a2131c27b85fb0ae2157c23182df0fa20c6c2ad840300aa1ec4146838f0665040e2688103049203fc2b888f111a21d34460410381fe1f5c1c687d709461ec207fc05d01fe040c09d8329049221ec3688249100e131c23182df10fe0c6c16a821f0a2e220a10fc40b00aa087c43c43298f1a1d8c3c18733098e118c16f878706360b5419485170f150ca620580550f02087e146838f1539040e07f805d020604ee3c2887c8207040c07f824911021d3c43d838d09f617ec2ca813a820703fc27987830f120e3427d874f090217ec23181d10b2a1d0207fc0ff0492017408184d109ee17ec2ca87b7065227ea081c0ff09a213dc2fd8249061e18042e7855f098e040c3a287bd048e2be43aa87bb08c6102c16f80550f461ee41468760820703fc268823b048e092408187508253128c20e410389ee17ec2ca832881ff134427b86010a621b44409821f02521adc07f87730eea121c51b838d1886119c2d6877c81ff1b4426884f71026087c09486b709ee017412584f30b86208c20580ff051a015440c829313e503fe30185c10bf6157c2ca833901fe040c17783f9119904a630185c10e7a15741c68128843f204c36884d109ee180429885fb0abe165441288150ed61da4149821e902b092c11f84f317b6118c40a482590261b4426884f70c0214c42fd855f0b2a0a34412876b0ed2087e1c7821f187a28dc56b84670ede1df44278770904b0a3427b805d049617ec2af84c7104a206c45a8463071e0b7c3b6482589ee092c2fd823f0b2a0ca440a482389ee17ec2ca88cf0652209a409c05d09a213dc2fd8595118e1d5c194c46306511cee39d88868f0b09243c248078496204a3acc7570492091c16f87588fef1af411f868a8eff092411d877e8fdb1d8c11f88768fab1cf411f87ec8eb333243ac476d918e3324465421185be08423aec88710f6220c368882510fd1d3e39986959466204a2aec6950fed128e27d86030b82201c2514329865213cc3a0413b88c613cc443848103a21d0202ec05d048a1574279813b0ed91d36279846317b60a3427b85fb0b2a205c2514741837201c455a82ee82770fa41ff81e701de04ec39bc2311269017602e873704761d0239bc24900b91a56124874a80bb01740d587f70e7a13ec30185c1025304a41fc455d8aba0174420455d80ba1f543b68823048a1a5439b84fb0bf215cc21f824904e21d3c3ae824d0ab91cde39b874c9047091c3b2476d80ba0c3a311c3f3150d16a60d1862280bb0f1426381d908c6299416f81f9097212dc17285a900aa31cc02f809d142a190409d805d03711d5e3ab876c8fc31f8446e41d983b21d923fac8cd072222d23eac41d07221f543ad82470ee51f56125824910451d2666487d48423332410887f48e331d2466487468df3054437c81928e0b1c643824801884a1ffe22d844a8ffb1ffc3fe88010ec30e3c664475f8ec21d7c3d04761847a08fc3b044c3927a0b544a541438286130a253c06d00d2023c04a84a68287050c1e947278e4e0b5438448438b76179c2c5482b88be1f0211bc2c9046e093423389dc8c972414480882b0c96242a412c40910490eae07183aa904b11a416a8450901b102441282c88d6f203450f8af88c970b5432546378c6e1ada420c0a5062120e6039893c906b0af463e8520906333244c5482b9206241a396c37d06e60772390c98712ee0b544bf44ff86fa270c27f409d813a06ca22ac7a1127e01cc42542df8a0611520f7c4d303dd06c616f81b08aef0d2428584248a5f116c207842483d3054c0f444ff8a5e2a2c390417d8aee13fc55e817d177515de5e3857717691c8639683850e410dee1de837a90532aa4246422582da089223fc1c108fd20961268ce31089205e08082ee8c6b0a5c56886168ac72bec2b18b08835306a424345358c6a07fc29a4811943e13da407c02301d1128e1c883f9187e302a101c4a30405202e1fc880782360fc206fc0bf01bd200e0fb80148517101c504828b19811fe6204846f10891f861c788c08ac327f4204846f0ac21802147c463051d1f0642e812110520262004c009144d1e963e087c5056a1e923bbc4070eed1e6e25c86268c9f094c32747018f361c023efc8fd0d951eae279844c8f4f03bc03181128e2b0f2413345bf8192031c31a4241848208e22d1cd0d0b4515062a0871485170514146828a85b7140416d4111871a04422c6c1b9100606da03cc4e300f1136621f886288af13642c6423984721af2145c5bf08ae0a2a38ec6e107061c721dcc2e107711e7614b82950e0d1c661c787188f370e3c38a46ad87221ab206fc28d01bd1e3e03882ee8ecb1ce43a6823d0ec91d5e12487568ecf092c41340c181820cd2399c2490e661d3a0f4c1e904e11cee124878e8d2b1a5439d82470e791d7e125884a8cd319a453c44bd897a08f411d8812897b20c4123887684c312f444b823d104907ae049826103d5106641a81ed883207b440b473984961cde11f88148e67091c519473190a6005a248c3bd092106d60da81b284cf099c00b472f85aa22ea394c3b914a11c9623289cc8be317c438d4723910e08ec486471b905608f444e4711813e277a387c9bf0612054a2b8c5710e1e092c3bc44bd8476091c4204491897a) (ReplayFast.packedGroup 6 0x5400780cd087e2f6c187850b0a0a102c263827304e208344cc8c111592318c1d7835f073a09a2066c273011a131c00a800f09de033421f84f31872102c1d08c691162190c08584ef191601144f082a9138a09f4107843c819b30e41e4827304e22b2410688b118ca042c02289c4811b005400784ef087e102c26381d908c606cc0dc805519be0bd450a8045011a0a7c0ff864718e218cc05e892f19fe161c1f340bd89de024c4f0843d058210cc07082e50a4e27a4296408d933e1be203fc4c707e61432030c1fd0505009e2778c7d031a064415e8675027e104c114836b0a35003e279800f004e016e398844a804f13cc013804d8896118c0dc836505fa14ba013c27309e6112c00a803304e20054013845b009a003c33e800309e6093402d839f033e18943af806102bd016e10a8217049a116c33e84c709e60c7c565807f100212dc206850d00b6057c1e88c35149101fe63483410c45013663e8270804f003c22d830d00ca0fcc313400f801e009c00a84f3061e005c019c25704e1009e2798027043e112a013c4f3089613cc00783a1044e064413184850006033c20a819f0d12000459d8b47169600cc09781db0ada15ac2a98555030a053a007c4f3001e1c54225400f89e61ffc0668425081e223409580cd002a10942078191019e009c007808d00be01fc07580bc804f033406784f308961094206840f00060c34032804d0caa009a066c17509e61c5422d899f019a1be40d940cd99d60334081899f061a00fc0c8807e8257131c16f407f84c613cc1ce807e8207005427980e5002e0c3450a83e909e60054072801708b6131c146866918a617ec2af87590ec901fe0cf868916962a4c59d8b4702fe053411d812a80bb0cf4286401b950e112a00ac05d098e13cc00a801b079a0d64398810308c60b0c09d82230e4601fc11d890f01ff0cec51b407f80fe03fa09dc46301360f342638cb50a1a056401f80978462150a03fc4711101006e00a805d09e60d6409d80970206006c147872300fe1d7411d864b121101fe2808463098e139c26c899f0bc2054403f82a88037005409d84f30036005409d809704461c8c27d86030b8203fc11d880b120d025e09d805d06b2131c279845b044e23ac081809707fd04ee02e83590276040c094c46303d1040e25e801580ba131c2798015042205f42318103079a1cc416181ab0315040e081835902fa005423184d109e60bfc2428bdb09ee17ec2af8595090a0a3427987fd047604a43f841ab89a213dc300853103550bfe0c5821f844e0d920b2c6fd05de05920d5c21f04761b443fd81ab0c9d087e4028a371011084609d805d02fa118c1ac81e981360c4a081c10302fb005435a4159879a01542df815882eb13cc22541659062263a081c28f00b90056279801502060d6200ac05d09e61cc402e84f3044e005438a835907fe0a3c04bc01706c6064a00ac4c700ba116c475843f012e05940fb824704761c2c41e80151075059604b8247198904ee02e84f30e2904a62318bdb133e0a343c78150812f025c1ac84f30207182c32f409780ba13cc3988359044e0d94279805d0e2a170c21f84f300ba1c5422d84c7020623ac26884f50bf61804301855f0b9e17040948425080612c404b870d108a119c54f851e812f236446688bd0526025a094c4d109ea180c2e085f90ae618042e785fb0abe165408186d1051a1db404b870d07e20f4456b880d1125040e36889830c0219a438685cf0ff103fe2f1888909ea31d451b405d81fe01740818227048a04ec1f482f5025210fc12281650e8d04a6124812882cb079c0b2413b80ba040c3ab412981fe01740818227048a1fcc0948756820704ec02e810301fe10fc1138175048a13cc0be81e707d20bd412487370e7d05f609d81030e6504ee08180ff0fd6017411382450d2a04a61f482f502f9040e268824500ba03fc1138129020604ec27a85fb0b2a1d941f4807105ea05f43f8886f0fdd05f60f3843f02cb05d42798736827713cc2e1410380ba04a407f822702061dac39e843f0eea058c26882450da204ec27a85fb0c02157c2e784e5040e1da4233877d052630f4302876e8207017409484d101fe089c22d8245098e04ec27a85fb0abe040c3f887ef05260842081c24501fe04a402e82270276134427a85fb0abe18042e785950da210fc22d84c702fa05940818ca707d20b0c18682ff03d1040e27284670c0a040c40d88191546207a0b2c8cf117e0a4c0b283388207116c27284670c0a087c14684250962040c290421f9876215c464417d848a03fc094805d044e04ec21f817509e605f40f383e905ea1cda0bec4d109ea18042e786d109e6000c0be87f90ecd05f646a882f11f201cc0b18231161d04ee368843f071e0e0c3f788bf1172058c09d88c5140a287c103412980ba087c26880ff087e089c0ba8245065213d430185c1049204a4405874a825305f4123824902521d6a0bec1e707d203bc49a8c3102f90ca61c7838d0cb5087e07f805d044e087c122805d01fe134427a85fb0492157c21f822702ea116c26384f305be0ca40f383e901de1cdc3a2874305261c62194c2470ea61d641498754843f10fc12284f3071e09243d687430f5e194409d8561097d04ee302847b0276064c1ff413b937e040e186866281ff03fc39d805d01fe040c34988dc8207)) (q (ReplayFast.packedGroup 6 0xfc45358672821f11b46224103879e11841d3409d813a06c2029c20500a61142068c39b18a9031e23581330a29025e14a82cf0a39023618c838114a901f641f8aa708ad0186071893880bb0d64008c05d09e61054030801100fa113404181e707d233b409a808d02b501f603e801100c2017427980c701a217d40f5844706f2025a068c0c91615031e03e81410da101f6008806100ba0a8c03e830105e6161203ec13f00ba0044030825901a219ac35686630bfe13ec03e85fb02ba17540638c63066e213c169846716461b42068c103027600ce35a814b02921aa2008c05d00c200cc1e78465010629ec08780b1002100ce279865f006604fc05286628023069c06880110b1900ce02e8061006613cc09581e7145e2874676403382221b4401981430cd217c408981290c9e12f20a1c1110066018422e805d02220f3c2798231074229a40f041418cd212bc2f8413f89e6284a088c111060e018209dcb190da102f605e81df01c90096012866682571054226406180c2044620a87aa817b32d4317409d835e069a030c4f3082a09740ab802680bb091405e81110796132402e81d908ca0b0c030809c822304442f5877f02561872088c5eb02221864095c4d10cc219aa02ec5eb03b2281430080bd08ca0c9423a805d03b104a650286010a6228dc4234113940a17ec2e382470da2101c660871b099611ac0cb41118efe1fb205ec113022202f2089c067022304441248111047e04340a281131836101c368411389a221da088c10d028a044c3bf84d10221044e3b184d1021a0514088c4f70bf6171c021841a821b009c122410b81421fda081c637048e2a3a048c34b096602441a440e5996a176204dc4d505d901fe1df822114a101b640782e080ab07040f8402780da015401384e104ae1254138402780aa01fc27980e508be079c653809b02a6009a072c65509e6078c32f40cd8566147a03fc06d03b213cc007805500fe20cc1f4407f994e0c340a9847680c3092411d87a080ab01b4030807f00a901162e38044817b08ec124879280c30184050c2490c51018603086d6813b1df411f88a081031cac1c3871e80c30184036c00f0f55018602a806100da01fe1ff81e704e20714415406d940a180429885fb00da01fc3688081013a233446883d90d6502762e386d1164a28dc4604081940a17ec2ea85c707fe03ec0c08a270102233446587f506cd0206592872e80ff01b4033861902221892036ca050c0214c403686d1146e11d2036c45f03ce0ffc1f482f500da189c638863b0afe167c0bc87d480db019c30c82190b69019e3b5823f111d018600786cc80bb13cc12e40558cd2015402e82470d62091c50285fb0b8e01843f18b250fcd01861238a050bf6171c11d814b08360a5441b405d80aa1aa435a8a050bf6016e2e38ccb0da101560078260808b0a6c1014043852a19aa01fc77d00e62352019c4f30d5d009e118826c802b05dc0e4826c801f13cc00a800f004e00fc2058055087e129c019864d053e07fc277840b046631a42a182250c8900ce013840b007e0154231843f001e00544cf84ef0b1a011405082a9013a06cc13e807b03e6273c0b7843c804f05d400a8033004e116c12d87c1007f003c20c4033804e13cc0404027848a003e00a84f3001e0df4013850104ae00cc01f82f700862a2c1e684ff148e031c02d403f84e21c543054033802a009c270800f06fa13cc033806d05ee00cc23f840b00c2079402a8a15007e0172030c4e108fe102c67f84eb0a02325441a804d00c20f9c322831f0aed00ce00a8033004d01b600a802704ae28bc0ec4067802a009c280800f098e13cc07281d908c629940ee4027804e019c27980170c15019e01381d903ca13cc0f3846317b6285400a80cd001e009c0ec81e703a21c0438988d70e09016e152829f0a6901363948a5104be09fc1dc402789e6009c026801702520f34007837d002a13cc02d8043151613fc52382a5053e031c336853480b701fc02d404d804e005427981d908c606cc0dc804d00da0bd4205843f09b2193414f8a1503fe18cc63880bc804f009c00787130e0a087c2578700804f003c27981d905ee0df41388269049a0f4455b8704801f00540138067001e138426384290a020f2424e40cd88c62f6c0f2803f00ba112a046c3cd0192044a033c00f004e02341e684c700ce0334231850d05ca09ac2a140f98476038612386aa811b13cc0138017001e074426380cd08c62f6c146899f187203840a8807111d6023436880f9047625144a68955127e2a8449d40f98ce2235447a88ef15422312046cc530bf616542af808d02c9038623184c707922ccc6328ac8819b13cc0138017001e07442f88669011b2c843684027801e0054013840b03b2079402a8a15007e023402ec463036e01b4205805509de131c326829f03fe0544638864703f2169c02e8140811b076423180270816015400781e5142a06dc0ef899f0325009e00784f303b2079c225400f801e10fc0468129004d0286277899f055209f463880f90879009e139808d002a003c066843f09e6131c32a80e117b6141401383cd09de102c2638271041a084c05040e198d2102c26383f30c8a009c030407f879a13bc20584c704e632d4138820d042631f43238585007201fc28280a182862664050810c819b0054019808d09e6) (q (ReplayFast.packedGroup 6 0x10b2014c24f181d002e12b8a2e800f1ae436681470d4900165c9811b000a04645e44005818a2f4401a8bcf005e2cfc005862b178600145e58037066209e40038abf059a226c29b85390b12154414e82e9161e01a41d28bd505ba045408b8028800f00bc59f80c517a200145e58331006a2f3c005800717aa013c1d28b0f00d60ba401880ab1719001e002800b0c56001c2f6806b01e9001e01a8bcf1786113c5e5802f167e002c5218a45178a32e45d9812f183e26942b38b0f0b22001c173831100720c4a002c09317a603145e88005059606145e64005805e2cfc015800b0c562f0c02c85390a8a001458780fd00ea066c0ca8bc5037e1262002c5390a9a14dc65d802f167e00ac005862b178600d45e780690c120bf41d2819501e22f5432b818703120014061403985ea021401c40359726046c5e98077171a04dc0be402f80c600ec01a802f00922f341608699019d018e0248bcd0076027c01a802f050e298c06b40498076027c5e88bcb058e19aa01dc02f00920ef40318bcd00760362031c049068e00d405988608077002c01d8035001601241818b0f013e2f4401780b706a60fec5e94049813e2f4401a80b5179a0bf45878049179e31a455f8063016d012605a8bcd013e2f446348abf059631a455f803505fa2c3c05a8bcd009217dc29e857901460cbc05880d28147027c5e88035005e0fbc303839316d60d4c0578bd307ee028a05ac0b3013e00d40178a1719ce218419f80b5060e0a8422640b58092002c522860d150e0c4a059c27d016a02cc5218a450271027e0178b9307fa05da01ac035161e2e4c08280f4806b036c5c68b93013e2afc01a8bcb009200bc5218a4501ba2f441a289d305f6108415340dd80d603c400580dd020e2f3416585f70a72151408c8bc90c5617b45e1819b1789041e1e48a1719ce1834133831281bb290c52282fb185605da06dc071005e0f2444a40d9984a2f3a04fc0351796002c06e4035806a027c5b54035806a2f440578cd502f100d601a80a3971a01de08a8b92806b027c5b580af01e22e4c0518bcd058e00d41748bcf02362cac5e94035806a002c03b85dd157d028e5c9809f16d6046c5e9836d01b5027e08b8b9280ef26ec2fb406386a20362017c02f0146033a017c02f0212027a017c107023a2f2c0318abf005e03c408f800b161e32c40c580770a8e14ec2fb865d024e110c1888a59079e0c12083ca43148a041c4b681268317002c17382e90c5a19245e7411f823e028c1d0412780160c5208fcbd101460bdc64c8bd10146072a08ec0b1014622c2058c0af01622dac08e8b8c81bb01241bc40d986ae036c5b5403b80762afa051c0a300160c4205bc2cb023e17da051c3cb013f002c5218a451a49024e6348abe80532e341d18c7b16d5002e0148bd5013e2e4c08d8119022a045c5e98bc9171a2dac00589ea8053028c55f809f161e00a406c80930cba016406e8bd3172602dc07ac1151719024e0498bd101ba2f4c1fe80d9179602945e280a3157e027c5878b9306c22f9c16088ad0cf60fac213827507462f3c28782e9022a0b5c5c6858f0b2202dc2d5854b195e11cc0e98a0281bb046c5c94093972605dc05280a3013e2c3c5c980d917962afc01482cd00b2037429c8545178a024c05b8b8d01ea066c03a8bc3032a28aa05bc5390a8a03645e580a3157e027c58780291726045c5b580b7024e0ba45e78137876231ea093c07701e203a206ec53f0ade14e42a280dd178903660528bc501462afc04f8b0f00522e4c5218a4503162f340c68bd10596016429c853f023215142b78bc90236045408b8bd3171a2dac06c80dd976614a40d18127126a075a06cc0b7011e03642ef84f1043604dc06e418d9726046c062c115022e2f4c5c680c516d5062e5c98179030b275c0bec11716d505e65c9817782362f4a029c40700a505d62638a7082df0b9401e8c970a85040e2638083020505b6222801682cf0c6c4f8416592b208ec47b415f89aa11ac1d6401b803611220aec3df0956165c29181cd0c61037e18d867f0bf6157c2d7833501be30ea0adc37f0d9505662838503088a25fc13387b300c212dc037843082a3131c2808a70826b0f3403c40c994da05e4244409984a60b2201fc03f105d0206350823b0d3d01be22d8cb918d21092025c2430db500b602e84ef005a117c02583cd099201bc27d85fb0b8e01ec14688a7069901ee68086d080df0b6c22f83cd09920df44b58565148e12e41468b330d3a1994040402d805a10540ab80270831012e02e804b09e61054016806f0192009c6528157004a056c09a82ad08be05b421e8b3105820aac188404b819200b420a84f308f2012c037c233079a132403188aa8097009c652815702ce01ec04c402d850a00b42798427082a012c22e87e88097253c1858379060e0b9c078849f00de0b4c1788c8118661f94025863d087209d41a880350afa0afa037c2e504de00f4041815707e500b6191831f098212e422e83cd09920a04619802d02a20f4c037833f14f619520a8c4c900ba124c209414f852a121c2e4841a829b131c0a6413786d20dbc09b414d88c230520a4c35d0b9631320a1c4cf12f9050623e8678827f1024228413b8a060f042504133898a140442c412b872a1a6418f8c2719e504a6476877b105a234c44f86d111f60eaa089c3d70223) (ReplayFast.packedGroup 6 0x6ec11580190da9008e20286bb0046136c0fd84a906320c6c36386c901ce1fda011c6bb084e1b5400886cd001e123c027869e804313142698a75021e179c2f783d10b8e16542e0851d0d9a118c01082df07b60e6413487f68043118c36583d50d920a3c33e868b0d8a142402c401f8fee1b0400ec01f0c0214c424384670039007e0a184fb0d8e21343ef8251140a1b5a00ec4c7091a00c435f86d108d228dc36786d709ce147c27083d10d76134401b8c5f08c6217c365401b8d820df41c4884d00ae1b1a009c10311b61aa2006cc2d09be140426283e1137e003463f80b9004606b41b8400d86e612d421a848a800701b405d4001898e116c16f80030bd6000c183800d005e10fc000823f0492004c44c85fb13f9004e2ca86210b6a019c449829315ad000e222871480030c1c0068003005e10fc009801b003e0004010838f00661eec3c5829309a214cc00e4033887e0034183800f0026006c01780030846007c000802105c6123c20480330e7a1dc43b5876305aa0a4c0b18bd68067003400d8307099a0e3c27a823b0f2e17ec2af85f90636332450882930f0500863d487ad0ed2200c3c04001800213ac4c2401b8a0210fc222801a803f00cc3d24013801a00bc21f8445060e005c00987b70f8a1f0c2ac87ca8027111400b8307001a00bc21f80130b4a180c50287d9097e316a009c0130d220a4c3da87a90ab21eb2009c01d003e004c3dc87610f45007e25f8748803b1eb43b087ce8027102423780130f520e3c62d8c6b0bf6175422982350f2d004e16a801e801b00bc21f8445060e0594006850f002e004c3ed87bf0f661f243e9801d0526007e4fc85db0b362b5a009c445005e1c5c222843f02ca003418386d108de1024009897f0e4201845104013888a10fc0178165001a004c3688293088a143c00b84ad003e0b5401085a113f1004e2228307055d00362228307055e111421f81650006003415a8013134200cc4da40138026111400b87dd049223fa009c445087e0594001800d056a140400980330f9a006e1e4801a8067124c3024013888a10fc0b284090006003415a802f0026092447688df11c60b5418d82930c0a0ccc23385a28027111401784930c0a0772006c44510d1000e001849f092610fc52c802f088a32dc000830708b6131c18682c500c630d4302841f0026005c043816f13a629640b7800d039e00f2006c0d7096a0034076821d038e0be44368686801b08c41068cd0800700bc2228cb700020c1c0018401103a127c1e4800d001e108c388803f15a62b545678a8500660ba41c78706807f00fc5d7811b180500fe019803f05f21cb416680ed0ad203cc5a7403f980a046c5d8400d8e2e1c0c384800d0d4e0a4c5698be902fe2fec2118bbe800732dc31f8002805f111424f802f007b08c41398358805f00f465b845b0dee00bc22d803f0f3621ca01fc001103a111465b830708b6131c1198cff002e03dc0b78a64807b00bc22d8425096e189a017c001078a10fc34b82c5088a32dc1838423001e00bc0b240338df61bfc16a86f4803f0924476401d8fb61f4c16a87be801b1c9c39a400388b605ea000c01f001a000c18383d108b611141f0801d061a005c0458033001e11643088423083e1a64023866f000200fc11d84548067124c18383d100061114006801d07c2005c09480eb05c60c340458033132626ac4ad87db10ea01cc0718b02806708ec3cf84c3109220e458e401d861a11140908715060e116c26383fb00c9003600f83e1001a023c1bc8003098e10fc01986790039000e001801f87da140401e401d87f625b2001c003011e003400e830708b6131c22283e1002e007c21f83fb00d201940aa800e803f10fc047800d06f2025400f801d08b6131c0b98653185501a6340868508de1a0a001c003098e116c2f98c2a807b116c2638c2a80070c1c1fd82e3061a2a1c22d8445098e140425b826f05ca005c037803d00060196562862b0369018e61a8c2705121092019c0950905001e019800680a711ac029404f8462013a02cc293102e0fe2020ca090da100b600286d280130a64148828d0796001436b86cb080e01644ea8a7700821b5427f8a050c2a17ec2ea80d500c60b4c4fc86cf005a1a2c065824b047e029c0044063993e0d9c364405981de00140b8805907d619da02cc4c906a9012636886cd000a1b5c23784d300b2012436a86110bae19841e882d306ee1b12024c5030091016636686d1000a1b5c23786c90926001436b830706161b2c03283d502ce19e430886c5024a1b52024ca6f002b0f2c1e083c70d8a1b240b386ca800b186c002825b0db9001602480590daa0174366843f06b21b3c35d869f0462058c00a800480b31aec30d84430d9e1a7c0a48163000a08b42498c4d0616054a024c49500921aec02c8443189a1b3c34f814902c60014135822c80b3012435d86d500ba1b3421f869f093608c4367804f82c60012024c49509c20d6201dc6c100761b1422086cd009e0124363404f8d820c641c0804f0d86296c368404f898a0f1c2c980330c690126362861b0092174438783bd0d861b4422086c90b721b32024c6c100771b2c01d84410d9900ee36284df0ac600e622186d2806f1aa401ac23d0d7900a601486bc8063075434f402f88b6131c54382df0f2a056431f8641056a0f72015c4cd1022)))) (q (q (ReplayFast.packedGroup 6 0x1b34002c0070009002600280130da6000421f86cb0d9e111436a86c1001e133401d8c4307a20d6467f848f0011004e1ac801f0daa1104002848500261a7c36786bb0da211a420481a8802731542ab8cfe80131a7c02786ba800b001436980130daa002400f86cc8027004c00286d30dae006400d801d0d96004c00286d3005a1b5a00ec01909c6004c1cb831f000a1b4c36b802b0d9a110436784d3021e0f441ea85b106ea1b2452c813100fd006e01586cc80331b5c3638013000a1b4c00d86cd005a110436580190d9d006e36880050da61b5c36384d5002611ac203841108a20f4434d83da80332a54089401380321b3436b86c500261b0c14d800500461b4a00cc0190062004c36180050da61b0436b802103de208412686bf0c1609c200cc6d50d820014369801d0fed004e36b80130d8e135400c86d50d46001427a85fb0abe1b1400486cd0af60a341ce8461098e00e41e38bdb1972063a00cc0130d8e1b143608b2d00321b3414b801b1636173200dc6c100321b343628d030da1006600986c50dae1b0459686c7000a1b4c22086cf08da0ad4162801909fa11f460340198d821b1c16286cf056a1b5c00286d308da11f45f940138026006400286d30dae142400d86cd08821b3c65b846d0282053200dc0130032142467386c10d8a0a5c1ac822b0d761b4436b84d7000a1b4c06382530d79006600986c50dae001436980150d9a1b0400c86cb078e0e6434f8cb70da2190c0ce84a10d51006600286d30dae252457d40158fee040c01b40138daa002436680050da6006c34f80130fed00160028015007e1b0400486d5082a00d2002c0050d8a1b5c3618015088a1b3401986cf005e1b1c36086170f22147200ac0410fed001600280190d8500163fb8005088a1b04366803d008e005436840058daa00243668001087e1b3c4c185f9181a001436b81710a261b42023c03d02e2117402081250a2212e41f2894f00be19da020c6d5002e0024366403d80021b3400486d5006b110c02486ce80331b0436b82e700321b2c00083c50d9a00cc00486cf0daa134c202851d00f2171436383590b6e0ad4068842f0d76058c34f401985ce1b0436b80350d9a00640b6803c8033006454a403d8d820b9c01a86cd007a111436a403d899627dc345873907e20f5401e403f888a1b32002c6cb0da20054366803f000a1b5c00c86d50742132c27c86010bf2173c60684cb087e1b3c34f840908de081c51d8163085602241e886bb0562282c364403f800a1b5c36884ed087e1b5400b86cf0d1611bc308824b07aa1aa401ec0fb0d91005600286d70032002436a8015072e0c7c0e1812518d2190a00ac0090daa1b0436586c502ce0054364850314dd0066360803b0daa111422186cd0d9e00f42848049003100f6360803b0daa110c367844500921b0401d86d508861b3c22286c3005e0f1403c403b80120e4436680010d9500e601c86c50d8e056c28781710d961b0421d86030076314c36a403b8886348436740398d8a1b1c0ad84d50a1e05c436586d300721b343608c5f022200c436a40398a1e05c436286cb16121b0200cc6cb0d86002436a850f052a00d4369802b02e22a5400c83f1105216ec2de82650b8e16542c1841b05de16a416840358d860a5400486d5082a00cc367851d0b9a025c2cd85c10d8e0bbc09a80790d160efc08083f50d9100ce366800908861b52017c6cd0d821b1414d851d0b9a166c2d285c1005e1b2c284854900b20fc466482d30d160f4455786c8805f1b3400486d50d8214742e2857307321a7c11c86bf18aa1aec04c86bc805b0e6c016802f00631104367402f8d8e13541e28161021d00b622086cf0d7a07bc269810f04a60f4409586ba805700ac20a803080570c7c1cb81c3051a008e10286d080331b1c54a809a800f002436a800706b100261ac84f300ba006436786d1080e008c36982bb0dae132c01b86151412117c0f381450372009c18386c10cc20024362402380ba186c01a86a900461b5c014c257056d008e07f86d0800f1b0420a84c500461b3c01d869f0052001c36183cb0b261aa40e9848d00b6179a011c4150046105401484df098a140401686a900561c9436585630d8900b620a802903321b42015c00701521b0a014c02d0047001c36140198da21b5400c86bf00461b5c2378028804727f430085310da2101c2668c1b028a01040f6883f0da600b4361810d05360b6c36240198daa1334368840700ba306c4fe81450bf618042e385d50a62006436b84e108ce00ac22981810d7a060c35483ff0d3e032436940198daa27f430085310bf617543688407099a306c0a2803708de114c0c083ff14ea1b4a003c6cd004600bc0a280070d820a5400c86d307d2110c03886cf05de33d428e40198d9a008c017800700321b140de86bb0d820a5435e81fb09be0b9c01986c709ba00e436583c5073602f404886d1062e1dda01cc6c1052a2a5442185c700f500be01186cd005e0064362402f8d9a1b0414a841b0b8a16dc2b980230d7a1a7c0de86bb03f600bc36780330d8e137401c86c70d820a5420d85c709be1b443bb831d0d9216643658a95108500ce1738031826a1fda017c2d9046e1b1a00cc32f003200ec36740238d9a0b9c36a8011004e13840a2815708ce002c369814f0d81006620282e70536048c2e286bd0046) (q (ReplayFast.packedGroup 5 0x140430f83c300361b8c1f1820910aa1aac05685b30095008e008800280370f0c280801310a20022009c0030a02131437480130d56216436f80970cd500460998008801730ec2ce8019181a140428186f302be1b92003cccb0101000e37686f10006001c37940038de2000c37480050c3e091c1ac86ab00520042001c6f1000a140400185fd048e0284355858100320d0c27d4003800a000c01186e680070fbc378800b0bd216f400184e9000a140430f824706b20284355858104620d0c2d9858b0ddd002e002801b0dde091c355800b06b1006e2f48359034a1382001c0050a02000c37480190035008e2808019848e028400c86aa80371bc437380030dd21b8c002816b00361b84124868d0bf6157c0a886df154619aa00dc0030dd2001428082470142160435540038de21b8c002802300061b9c1cf86e302d617ec01180250dca294405f801b025900961d481150571000e267800500ba13dc12386ab021617ec2d780030dca140413b86df0dda18e442d835880471b8c26786e10e3a0c6427c85fb0abe0304028868d0dbe091c355808301be1e6437280030dcd008636f8017800e1bc400280170dde11ac51b81f50bce179437285c7181a002421b828f0dc61ba42038417008a0a340d086e0802f005c002401f85a62aba00bc0070de2091c355845f0a221b941ea82d50c1e110c3754007803e17542e384cb002e33040a2800702160a2c0138358802f008c08584f30042143c00b4023800a08ec3744021800a03fc11d86ee803f132c347401d803a08ec355401d898a105400e83c507360c1c00f808502d212e41a48d1918d20204012814b0afd007e1e28415060e0e6c262809109722aca00ec4c5021602141e48307082a19ac3ce82a70f4e18f200dc14b010100661e48850801b18141cc800c802b052c2e38a6c80070d6400a83df077a006400d80cd0a4a198c1848002803700641ef83bd00360c24001837a8037006c00a866304e1006e00a849700a900661ef801904e214940e080e4803300541ef8cff0cc60294139801913fe08c200cc019197a09641ef827b002a198c184849119fe146400d80210c8d006e3e382e08033005433184a507be0294139837713b222a200ac015197a006c00c401587be33fc65e822f04e6005426f8230802b0f7c00e8cbd002a0adc12c8cff04f608bc13980d5003e08c2010c20105c1007e1de8503098a166404e401d817a32f4117827306420c9c454401b877a05742c94019877a0f7c00a801900da0eca00cc32d01d100561ef83bd0ba60edc1958c1705c1004e1238004801f0924002400981c20012003c0f9000b001436680150012) (ReplayFast.packedGroup 4 0x4c36f83cb038612e425080e08027010c006c0070de60004373800d0dca0f5400182410db6315436c800b0dde04f4376400d800a000437380070de6000c12386ab02761b7c37680170099002e00386f30006110c37584d3000a1114374808104821b6c62a86d903ee058c00a857504aa082a000c359000600341be839b07321b8433586e30632001408582470d561bb452a86e90002040c37786df0526002a006c0070de6000c62a86d909ae0014085824704d20f4437684110dde000400e86e8800f001c37380030026003437140138cd6004c37080070dce140400280190dd202343764013800e1b9c001839b000e1b9c00283590216091c05e86aa800f042c00386ec80232c243354007800e004c37540078006006c374801102661aac00385c70bce0094013c4430ddd004600d86e900060044371866b0dbe04d437085b907160d6c37283b50ddd006e22080028023000c00884410dd10046001801b0021009624681d30101006e00d86ef080e000c3358385097633ec23385cd13fe008e2e08a9e8037110c001401380361b8c009801b0dc6008c377807d0cd5008e22280028037006c37280030046009422286ee8023004436f402580361b9401184090a0211a422882d502ea1b7a011c0030dd2008c36f85b9026a1b8200dc4270006))) (q (ReplayFast.packedGroup 3 0xc1cb86e100021b9c00386f30cd624c43728aaf0215003600580010dce001c3798003001a0f441eb83d50dc61b941cb866b0dc2003c36f8a750526179c2ca82eb003e042a007c0010dce001c379800d07ae1b8c1ea86e5064e0f4423683c107661bb4169813e801b001c32c86f28017001c379800300161bbc12086db18aa1b6426b800d0dd2003c220810f0dd5003e00686e90006000437380070de60f441eb83d50dc61b9427183270a9e0dc41dd844114b1003600182410db6315400086e7000e1bcc00683d107ae0f5437186e509c6153c007852b069e1a32006c00d0dc2000400886e6801b0014001800d051a) (q (ReplayFast.packedGroup 2 0xc37680270012003437480010dce001c37980530041003600d800b82161bac00880070de6134c005837d00021b9c00686e507aa184a006c00f0dbe1bac00686ef08ba14440014011800e1bcc375846f0dd9003e375800d0dde002c1be80010dce000c33584450dd2152428e809705a6173437180230016) (ReplayFast.packedGroup 0 0x1411d810b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19452 : (runProg 6 (evenMask 217) (s19452,get4 s19452 0) p19452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h15 h28 h30 h64 h76 h80 h84 h90 h93 h100 h103 h104 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s19452 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5107 u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6184,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7814,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3862⟩,⟨⟨Z291,(R Z5320 u90 90),Z291,Z291⟩,⟨(R u65 Z1694 65),(R Z6716 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2875 u103 103) u117 117),Z4704⟩,⟨⟨(R u30 Z666 30),(R Z5420 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u104 Z1966 104),Z6925,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R Z4846 u12 12) u76 76) u100 100)⟩,⟨⟨Z1023,(R Z5690 u100 100),Z1023,Z1023⟩,⟨Z2244,Z7275,Z2244,Z2244⟩,Z3651,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5200 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1387,Z6268,Z1387,Z1387⟩,(R u116 Z2598 116),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z366 71),(R (R Z5339 u90 90) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1755,(R Z6754 u28 28),Z1755,Z1755⟩,(R u57 Z2939 57),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R Z5509 u93 93) u100 100),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u121 Z2115 121),Z7045,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3259 u128 128),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R u30 Z1087 30),(R Z5812 u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z7446 u28 28) u80 80),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3710,(R Z4978 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5229 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6408,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u116 Z2694 116),Z4104⟩,⟨⟨Z459,(R (R Z5360 u90 90) u100 100),Z459,Z459⟩,⟨(R (R Z1813 u100 100) u103 103),Z6811,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u121 Z2963 121),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5544 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2173,Z7100,Z2173,Z2173⟩,Z3359,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u71 Z1165 71),Z5968,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2382 126),Z7563,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3762,Z5012⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5261,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z6538 u28 28),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,(R u126 Z2815 126),(R Z4306 u90 90)⟩,⟨⟨(R u15 Z603 15),(R Z5381 u90 90),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6887,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,(R u121 Z3046 121),(R (R (R Z4816 u12 12) u76 76) u93 93)⟩,⟨⟨Z917,(R Z5589 u100 100),Z917,Z917⟩,⟨Z2220,(R (R Z7192 u28 28) u80 80),Z2220,Z2220⟩,Z3519,Z4936⟩,⟨⟨Z1212,Z6020,Z1212,Z1212⟩,⟨Z2433,(R Z7648 u28 28),Z2433,Z2433⟩,Z3824,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5114 u84 84) u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1358,Z6206,Z1358,Z1358⟩,(R u57 Z2518 57),Z3875⟩,⟨⟨Z296,(R Z5326 u90 90),Z296,Z296⟩,⟨(R u65 Z1701 65),Z6731,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z696,(R Z5426 u93 93),Z696,Z696⟩,⟨(R u104 Z2071 104),(R Z6939 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u126 Z3204 126),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5707 u100 100),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2250,(R Z7299 u80 80),Z2250,Z2250⟩,Z3661,Z4959⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5204 u90 90) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1393,(R Z6300 u80 80),Z1393,Z1393⟩,Z2632,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z5344 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u100 100),Z6761,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4768 u12 12) u76 76) u90 90)⟩,⟨⟨(R u15 Z762 15),(R Z5514 u93 93),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u121 Z2123 121),(R Z7058 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318,(R (R Z4882 u12 12) u76 76)⟩,⟨⟨Z1105,Z5831,Z1105,Z1105⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7461 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3719,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5233 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6428,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z484,(R Z5364 u90 90),Z484,Z484⟩,⟨Z1822,Z6832,Z1822,Z1822⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4791 u12 12) u76 76) u90 90)⟩,⟨⟨Z877,(R (R Z5562 u93 93) u117 117),Z877,Z877⟩,⟨Z2183,Z7121,Z2183,Z2183⟩,Z3378,(R Z4913 u84 84)⟩,⟨⟨(R u71 Z1172 71),Z5984,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),(R Z7588 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3778,Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5277,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1614,(R Z6556 u28 28),Z1614,Z1614⟩,Z2826,(R Z4422 u100 100)⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z5392 u90 90),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1931,(R Z6891 u28 28),Z1931,Z1931⟩,(R u121 Z3056 121),(R (R (R Z4820 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5615,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2228,Z7211,Z2228,Z2228⟩,Z3545,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨Z1224,Z6040,Z1224,Z1224⟩,⟨(R (R Z2451 u79 79) u103 103),Z7712,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3828,(R Z5072 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5171 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1370,(R Z6236 u80 80),Z1370,Z1370⟩,(R u121 Z2547 121),Z3883⟩,⟨⟨(R u71 Z319 71),(R (R Z5330 u90 90) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1715,Z6741,Z1715,Z1715⟩,(R u104 Z2907 104),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R Z703 u94 94),Z5438,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6978,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,Z3231,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5736,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2259,(R Z7404 u80 80),Z2259,Z2259⟩,Z3670,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5208 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6324 u80 80),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u116 Z2642 116),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5350 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,(R Z6786 u80 80),Z1765,Z1765⟩,(R u121 Z2955 121),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5520 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2151,Z7065,Z2151,Z2151⟩,Z3335,(R (R Z4893 u12 12) u76 76)⟩,⟨⟨(R Z1123 u94 94),(R Z5848 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2336,(R Z7470 u80 80),Z2336,Z2336⟩,Z3737,(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5239,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1560,(R Z6456 u28 28),Z1560,Z1560⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5370 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6860,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R u57 Z3022 57),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117)⟩,⟨⟨Z897,(R (R Z5568 u93 93) u117 117),Z897,Z897⟩,⟨Z2189,Z7148,Z2189,Z2189⟩,Z3489,(R Z4923 u93 93)⟩,⟨⟨Z1182,Z5998,Z1182,Z1182⟩,⟨Z2401,(R Z7593 u28 28),Z2401,Z2401⟩,Z3787,Z5033⟩⟩,⟨⟨⟨Z247,Z5290,Z247,Z247⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6614,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R (R Z2848 u23 23) u39 39),Z4590⟩,⟨⟨Z652,(R Z5400 u90 90),Z652,Z652⟩,⟨(R u104 Z1951 104),Z6895,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z3060 121),(R (R (R Z4824 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z964 u84 84),Z5636,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2236,(R Z7249 u28 28),Z2236,Z2236⟩,Z3564,(R Z4944 u90 90)⟩,⟨⟨(R Z1231 u84 84),Z6074,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7751 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3833,(R (R Z5077 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5196 u90 90) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1375,Z6252,Z1375,Z1375⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z3986 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z5335 u90 90) u93 93),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨Z1728,(R Z6749 u80 80),Z1728,Z1728⟩,(R u116 (R u104 Z2916 104) 116),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5452 u100 100),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u57 Z2086 57),Z7009,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3255,(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u30 Z1078 30),Z5772,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2274,(R Z7427 u80 80),Z2274,Z2274⟩,Z3675,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5224 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6356,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u116 Z2647 116),(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R u65 Z428 65),(R (R Z5354 u90 90) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6796 u28 28),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u121 Z2959 121),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5530 u93 93) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7079 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3352,(R (R Z4903 u12 12) u76 76)⟩,⟨⟨(R Z1128 u94 94),Z5958,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2346,(R Z7512 u28 28),Z2346,Z2346⟩,Z3758,Z5004⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z5245,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1588,Z6500,Z1588,Z1588⟩,(R Z2745 u61 61),(R Z4206 u100 100)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5375 u90 90),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1894 u5 5) u39 39),Z6878,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u57 Z3032 57),(R (R (R Z4799 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z913 u84 84),(R Z5579 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2207,Z7160,Z2207,Z2207⟩,Z3501,Z4929⟩,⟨⟨(R (R Z1205 u8 8) u23 23),Z6008,(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨(R u15 Z2411 15),Z7608,(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3806,Z5050⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5315 u90 90) u100 100),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u1 Z1666 1),Z6660,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2858,Z4632⟩,⟨⟨Z657,(R Z5411 u90 90),Z657,Z657⟩,⟨(R u104 Z1961 104),(R Z6907 u28 28),(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4840 u12 12) u76 76) u100 100)⟩,⟨⟨Z971,(R Z5665 u100 100),Z971,Z971⟩,⟨Z2240,Z7265,Z2240,Z2240⟩,Z3633,(R Z4949 u90 90)⟩,⟨⟨(R u57 Z1242 57),Z6138,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7765 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3858,(R (R Z5085 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5110 u84 84) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1305 30),Z6188,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2507,Z7820,Z2507,Z2507⟩,Z3863⟩,⟨⟨Z293,(R Z5322 u90 90),Z293,Z293⟩,⟨(R u65 Z1695 65),Z6723,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2877 u103 103) u117 117),(R Z4716 u117 117)⟩,⟨⟨(R u30 Z669 30),(R Z5421 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1968,Z6931,Z1968,Z1968⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4847 u12 12) u76 76) u100 100)⟩,⟨⟨Z1032,(R Z5691 u100 100),Z1032,Z1032⟩,⟨Z2245,Z7289,Z2245,Z2245⟩,Z3654,Z4955⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5201 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1388,Z6272,Z1388,Z1388⟩,(R u116 Z2602 116),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5340 u90 90) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1756,Z6756,Z1756,Z1756⟩,(R u57 Z2940 57),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5510 u93 93),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u121 Z2117 121),Z7046,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3260 u128 128),(R (R Z4875 u12 12) u76 76)⟩,⟨⟨Z1088,Z5821,Z1088,Z1088⟩,⟨Z2295,(R (R Z7449 u28 28) u80 80),Z2295,Z2295⟩,Z3712,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5230 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6410 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u116 Z2697 116),(R Z4108 u117 117)⟩,⟨⟨(R Z461 u12 12),(R (R Z5361 u90 90) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6814,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u121 Z2964 121),(R (R (R Z4788 u12 12) u76 76) u90 90)⟩,⟨⟨Z859,(R Z5549 u93 93),Z859,Z859⟩,⟨Z2175,Z7103,Z2175,Z2175⟩,Z3372,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u71 Z1167 71),(R Z5972 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2384 126),(R Z7568 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3763,Z5013⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5266,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1606,(R Z6544 u28 28),Z1606,Z1606⟩,(R u126 Z2816 126),Z4334⟩,⟨⟨Z609,(R Z5388 u90 90),Z609,Z609⟩,⟨(R (R Z1921 u103 103) u117 117),Z6888,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,(R u121 Z3047 121),(R (R (R Z4817 u12 12) u76 76) u93 93)⟩,⟨⟨Z926,(R Z5591 u100 100),Z926,Z926⟩,⟨Z2222,(R Z7194 u80 80),Z2222,Z2222⟩,Z3521,(R Z4937 u90 90)⟩,⟨⟨Z1217,Z6028,Z1217,Z1217⟩,⟨Z2439,(R Z7689 u28 28),Z2439,Z2439⟩,Z3825,(R (R Z5061 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1363 u28 28),Z6212,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2535 121),Z3880⟩,⟨⟨Z297,(R (R Z5327 u90 90) u93 93),Z297,Z297⟩,⟨(R u65 Z1704 65),Z6732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z4735 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5427 u93 93) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u104 Z2072 104),(R Z6943 u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 Z3207 126),(R (R Z4858 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5714,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2253,(R Z7300 u80 80),Z2253,Z2253⟩,Z3663,Z4961⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5205 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1427,(R Z6304 u80 80),Z1427,Z1427⟩,(R Z2634 u52 52),(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z5345 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1761 u100 100),(R Z6764 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2949 121),(R (R (R Z4770 u12 12) u76 76) u93 93)⟩,⟨⟨Z811,(R Z5516 u93 93),Z811,Z811⟩,⟨(R u121 Z2126 121),Z7060,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩,⟨⟨Z1108,(R Z5833 u117 117),Z1108,Z1108⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7464 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3729,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5234 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6434,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z4150 u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5365 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1827,Z6835,Z1827,Z1827⟩,(R u57 Z3019 57),(R (R (R Z4792 u12 12) u76 76) u90 90)⟩,⟨⟨Z879,(R Z5564 u93 93),Z879,Z879⟩,⟨Z2185,Z7124,Z2185,Z2185⟩,Z3380,(R Z4914 u84 84)⟩,⟨⟨(R u71 Z1174 71),Z5988,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2391 126),(R Z7589 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3780,Z5020⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5285,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1637,Z6576,Z1637,Z1637⟩,Z2827,(R Z4510 u100 100)⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5393 u90 90) u117 117),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6892,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z3057 121),(R (R (R Z4821 u12 12) u76 76) u93 93)⟩,⟨⟨Z956,Z5618,Z956,Z956⟩,⟨Z2230,(R Z7217 u28 28),Z2230,Z2230⟩,Z3546,(R Z4941 u90 90)⟩,⟨⟨Z1228,(R Z6044 u80 80),Z1228,Z1228⟩,⟨(R (R Z2452 u79 79) u103 103),Z7714,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3829,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5193 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1372,Z6240,Z1372,Z1372⟩,(R u121 Z2548 121),Z3885⟩,⟨⟨(R u71 Z321 71),(R (R Z5332 u90 90) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1723,Z6744,Z1723,Z1723⟩,(R u116 (R u104 Z2910 104) 116),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5439 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6988,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4864 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5748 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2264 u12 12),(R (R Z7413 u28 28) u80 80),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3671,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5209,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6328 u80 80),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u116 Z2643 116),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5351 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1768,(R Z6789 u80 80),Z1768,Z1768⟩,(R u121 Z2956 121),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5522 u93 93) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7072 u28 28) u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3337,(R (R Z4897 u12 12) u76 76)⟩,⟨⟨(R Z1124 u94 94),Z5852,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2342,(R Z7491 u28 28),Z2342,Z2342⟩,Z3738,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5240,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1566,Z6460,Z1566,Z1566⟩,(R (R Z2741 u54 54) u61 61),(R Z4182 u84 84)⟩,⟨⟨(R Z491 u90 90),(R Z5371 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1871,Z6863,Z1871,Z1871⟩,(R u57 Z3029 57),(R (R (R Z4796 u12 12) u76 76) u90 90)⟩,⟨⟨Z909,(R Z5570 u93 93),Z909,Z909⟩,⟨Z2194,Z7149,Z2194,Z2194⟩,Z3491,(R Z4925 u100 100)⟩,⟨⟨Z1195,Z6000,Z1195,Z1195⟩,⟨Z2402,(R Z7594 u28 28),Z2402,Z2402⟩,Z3789,Z5034⟩⟩,⟨⟨⟨Z267,Z5296,Z267,Z267⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6632,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R (R Z2850 u23 23) u39 39),Z4602⟩,⟨⟨Z653,(R Z5401 u90 90),Z653,Z653⟩,⟨(R u104 Z1953 104),Z6897,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3071,(R (R (R Z4825 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z966 u84 84),Z5645,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2237,(R Z7250 u28 28),Z2237,Z2237⟩,Z3572,(R Z4945 u90 90)⟩,⟨⟨(R Z1233 u84 84),Z6092,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7753 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3835,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5197 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1379,(R Z6256 u28 28),Z1379,Z1379⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1729,Z6750,Z1729,Z1729⟩,(R u116 Z2917 116),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5466,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u57 Z2089 57),Z7018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3256,(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z1079,Z5788,Z1079,Z1079⟩,⟨Z2280,(R Z7437 u80 80),Z2280,Z2280⟩,Z3677,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5225 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6360,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u116 Z2649 116),Z4056⟩,⟨⟨(R u65 Z431 65),(R (R Z5355 u90 90) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1789 u3 3),Z6799,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u121 Z2960 121),(R (R (R Z4784 u12 12) u76 76) u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R Z5531 u93 93) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2166,Z7091,Z2166,Z2166⟩,Z3353,(R Z4904 u84 84)⟩,⟨⟨(R u71 Z1158 71),Z5960,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2347,Z7518,Z2347,Z2347⟩,Z3759,Z5007⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z5246,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1597,Z6508,Z1597,Z1597⟩,(R u126 Z2809 126),Z4218⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5378 u90 90) u117 117),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1895 u5 5) u39 39),Z6884,(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,(R u57 Z3033 57),(R (R (R Z4813 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5582 u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2209,Z7167,Z2209,Z2209⟩,Z3505,Z4930⟩,⟨⟨(R (R Z1206 u8 8) u23 23),Z6014,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2413,Z7614,Z2413,Z2413⟩,Z3808,(R Z5052 u117 117)⟩⟩,⟨⟨⟨Z287,(R Z5316 u90 90),Z287,Z287⟩,⟨(R u1 Z1672 1),Z6708,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2860,(R Z4636 u117 117)⟩,⟨⟨(R u30 Z660 30),(R (R Z5413 u90 90) u117 117),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u104 Z1962 104),Z6913,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4841 u12 12) u76 76) u100 100)⟩,⟨⟨Z973,(R Z5673 u100 100),Z973,Z973⟩,⟨Z2241,Z7268,Z2241,Z2241⟩,Z3642,(R Z4950 u90 90)⟩,⟨⟨(R u57 Z1248 57),Z6142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2482 104),Z7797,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3859,(R (R Z5087 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6200,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2509 57),Z7827,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨Z294,(R (R Z5323 u90 90) u117 117),Z294,Z294⟩,⟨(R u65 Z1698 65),Z6724,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2878,Z4732⟩,⟨⟨Z683,(R Z5423 u93 93),Z683,Z683⟩,⟨Z1975,(R (R Z6936 u28 28) u80 80),Z1975,Z1975⟩,(R u126 Z3197 126),(R (R (R Z4848 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5692 u100 100),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2247,(R Z7293 u80 80),Z2247,Z2247⟩,Z3656,Z4956⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5202 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1391,Z6284,Z1391,Z1391⟩,Z2611,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5341 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1758,Z6757,Z1758,Z1758⟩,(R u57 Z2945 57),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5511 u93 93),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u121 Z2119 121),Z7049,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3261 u128 128),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨(R u30 Z1093 30),(R Z5828 u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2310,(R (R Z7450 u28 28) u80 80),Z2310,Z2310⟩,Z3713,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5231 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6412 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u116 Z2703 116),(R Z4122 u84 84)⟩,⟨⟨(R Z462 u12 12),(R (R Z5362 u90 90) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6829 u28 28),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4789 u12 12) u76 76) u90 90)⟩,⟨⟨Z864,(R Z5550 u93 93),Z864,Z864⟩,⟨Z2177,Z7104,Z2177,Z2177⟩,Z3373,(R Z4910 u84 84)⟩,⟨⟨(R u71 Z1169 71),Z5976,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2386 126),(R Z7578 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3775,Z5016⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z5270,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u30 Z1608 30),(R Z6548 u28 28),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u126 Z2818 126),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u15 Z615 15),(R Z5389 u90 90),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6889,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,(R u121 Z3048 121),(R (R (R Z4818 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5596 u100 100),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2224,(R Z7195 u80 80),Z2224,Z2224⟩,Z3524,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z1222,Z6030,Z1222,Z1222⟩,⟨(R Z2448 u103 103),(R Z7693 u28 28),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3826,(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5167 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1368,Z6224,Z1368,Z1368⟩,(R u121 Z2541 121),Z3881⟩,⟨⟨Z298,(R (R (R Z5328 u90 90) u93 93) u100 100),Z298,Z298⟩,⟨Z1712,(R Z6733 u80 80),Z1712,Z1712⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R Z4737 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5428 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u104 Z2076 104),Z6955,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R Z1072 u117 117),Z5723,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2254,(R Z7322 u28 28),Z2254,Z2254⟩,Z3665,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5206 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6308 u80 80),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2635 u52 52),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5347 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1762 u100 100),(R (R Z6783 u28 28) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2952 121),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5517 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2128 121),Z7061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z1115,Z5837,Z1115,Z1115⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7465 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3733,(R Z4997 u100 100)⟩⟩,⟨⟨⟨Z87,Z5236,Z87,Z87⟩,⟨Z1553,Z6436,Z1553,Z1553⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z4154 u84 84)⟩,⟨⟨(R Z488 u76 76),(R Z5366 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1833,(R Z6844 u28 28),Z1833,Z1833⟩,(R u57 Z3020 57),(R (R (R Z4793 u12 12) u76 76) u90 90)⟩,⟨⟨Z885,(R Z5565 u93 93),Z885,Z885⟩,⟨Z2187,Z7141,Z2187,Z2187⟩,Z3413,(R Z4921 u90 90)⟩,⟨⟨(R u71 Z1175 71),(R Z5992 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2393 126),(R Z7590 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3782,Z5027⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5287,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6580,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2830,Z4562⟩,⟨⟨(R Z650 u93 93),(R Z5395 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6893,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u121 Z3058 121),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩,⟨⟨Z958,Z5623,Z958,Z958⟩,⟨Z2233,Z7223,Z2233,Z2233⟩,Z3547,(R Z4942 u90 90)⟩,⟨⟨(R Z1229 u84 84),Z6048,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7727,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3830,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5194 u90 90) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1373,Z6244,Z1373,Z1373⟩,Z2560,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u71 Z325 71),(R (R Z5333 u90 90) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1724,Z6745,Z1724,Z1724⟩,(R u116 Z2911 116),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5444 u100 100),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6994 u28 28),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z1076,Z5752,Z1076,Z1076⟩,⟨Z2269,(R Z7416 u80 80),Z2269,Z2269⟩,Z3672,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5222 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1449 30),(R Z6340 u80 80),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u116 Z2645 116),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),(R (R Z5352 u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1773,(R Z6790 u80 80),Z1773,Z1773⟩,(R u121 Z2957 121),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5523 u93 93) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7075 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3341,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z1126 u94 94),(R Z5871 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2344,Z7497,Z2344,Z2344⟩,Z3739,(R Z5001 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5242,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u15 Z1572 15),Z6468,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R (R Z2743 u54 54) u61 61),(R Z4192 u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5372 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1879,Z6865,Z1879,Z1879⟩,(R u57 Z3030 57),(R (R (R Z4797 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5571 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2196,Z7154,Z2196,Z2196⟩,Z3498,Z4926⟩,⟨⟨Z1200,Z6002,Z1200,Z1200⟩,⟨Z2404,(R Z7596 u28 28),Z2404,Z2404⟩,Z3803,Z5035⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5308 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1659,Z6638,Z1659,Z1659⟩,(R (R Z2851 u23 23) u39 39),Z4614⟩,⟨⟨Z654,(R Z5402 u90 90),Z654,Z654⟩,⟨(R u104 Z1954 104),Z6898,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z4838 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z967 u84 84),(R Z5648 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2238,(R Z7253 u28 28),Z2238,Z2238⟩,Z3574,(R Z4947 u90 90)⟩,⟨⟨(R Z1234 u84 84),Z6108,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7755 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3837,(R (R Z5080 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5198 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1381,Z6260,Z1381,Z1381⟩,(R u116 Z2589 116),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u71 Z363 71),(R (R Z5337 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1734,Z6751,Z1734,Z1734⟩,(R u104 Z2920 104),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5471,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u57 Z2095 57),Z7026,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3257,(R (R Z4869 u12 12) u76 76)⟩,⟨⟨(R u30 Z1081 30),Z5794,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7441 u80 80),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3707,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5227 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6364 u28 28),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2665,(R Z4068 u93 93)⟩,⟨⟨Z436,(R (R Z5356 u90 90) u100 100),Z436,Z436⟩,⟨(R (R Z1790 u3 3) u39 39),Z6802,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u121 Z2961 121),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z5540 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2167,Z7092,Z2167,Z2167⟩,Z3355,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u71 Z1161 71),Z5962,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2377 126),(R Z7523 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3760,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5251 u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1602 u79 79) u93 93),Z6512,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,(R u126 Z2812 126),(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R Z545 u79 79),(R Z5379 u90 90),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1897 u5 5) u39 39),Z6885,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u57 Z3034 57),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100)⟩,⟨⟨(R Z915 u90 90),(R (R Z5583 u93 93) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2210,Z7180,Z2210,Z2210⟩,Z3506,Z4932⟩,⟨⟨(R (R Z1207 u8 8) u23 23),Z6016,(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,⟨Z2428,Z7627,Z2428,Z2428⟩,Z3818,Z5056⟩⟩,⟨⟨⟨Z288,(R Z5317 u90 90),Z288,Z288⟩,⟨(R u65 Z1689 65),Z6713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2872 u103 103) u117 117),Z4666⟩,⟨⟨Z663,(R (R Z5414 u90 90) u117 117),Z663,Z663⟩,⟨(R u104 Z1963 104),(R Z6922 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u116 Z3117 116),(R (R (R Z4842 u12 12) u76 76) u100 100)⟩,⟨⟨Z976,(R Z5678 u100 100),Z976,Z976⟩,⟨Z2242,Z7269,Z2242,Z2242⟩,Z3644,(R Z4951 u90 90)⟩,⟨⟨(R u121 Z1276 121),Z6172,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2485 104),Z7800,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3860,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5112 u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1341,Z6202,Z1341,Z1341⟩,⟨(R u57 Z2512 57),Z7829,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨Z295,(R Z5324 u90 90),Z295,Z295⟩,⟨(R u65 Z1700 65),Z6727,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨Z685,(R Z5424 u93 93),Z685,Z685⟩,⟨(R u104 Z2070 104),(R Z6938 u80 80),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 Z3198 126),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R Z5703 u100 100) u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2248,(R (R Z7297 u28 28) u80 80),Z2248,Z2248⟩,Z3658,Z4958⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5203 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1392,Z6292,Z1392,Z1392⟩,Z2613,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z387,(R Z5342 u90 90),Z387,Z387⟩,⟨(R Z1759 u100 100),Z6760,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z2946 57),(R (R (R Z4766 u12 12) u76 76) u84 84)⟩,⟨⟨(R u15 Z761 15),(R Z5513 u93 93),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u121 Z2121 121),Z7050,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨Z1103,Z5829,Z1103,Z1103⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7454 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3716,(R Z4993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5232 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6416,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z473,(R Z5363 u90 90),Z473,Z473⟩,⟨Z1820,Z6831,Z1820,Z1820⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4790 u12 12) u76 76) u90 90)⟩,⟨⟨Z875,(R Z5561 u93 93),Z875,Z875⟩,⟨Z2180,Z7114,Z2180,Z2180⟩,Z3375,(R Z4911 u84 84)⟩,⟨⟨(R u71 Z1171 71),Z5980,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2388 126),Z7584,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3776,Z5018⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5275,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u30 Z1609 30),(R Z6554 u28 28),(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2825,(R Z4414 u93 93)⟩,⟨⟨Z632,(R Z5390 u90 90),Z632,Z632⟩,⟨Z1924,Z6890,Z1924,Z1924⟩,(R u121 Z3055 121),(R (R (R Z4819 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5610,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2225,(R Z7198 u80 80),Z2225,Z2225⟩,Z3525,(R Z4939 u90 90)⟩,⟨⟨Z1223,Z6032,Z1223,Z1223⟩,⟨(R (R Z2449 u79 79) u103 103),Z7708,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3827,(R (R Z5069 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5168 u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,Z6232,Z1369,Z1369⟩,(R u121 Z2542 121),Z3882⟩,⟨⟨(R u71 Z318 71),(R (R Z5329 u90 90) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1714,Z6740,Z1714,Z1714⟩,(R u116 Z2905 116),(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5430 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6961 u28 28),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,Z3211,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5729,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2256,(R Z7398 u80 80),Z2256,Z2256⟩,Z3668,Z4963⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5207 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6316 u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2637 u52 52),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R (R Z5348 u90 90) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1764 u100 100),(R Z6785 u80 80),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2954 121),(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5519 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2136,Z7064,Z2136,Z2136⟩,Z3326,(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z1121,Z5845,Z1121,Z1121⟩,⟨Z2334,(R Z7468 u80 80),Z2334,Z2334⟩,Z3735,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5237,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1557,Z6452,Z1557,Z1557⟩,Z2735,(R Z4162 u84 84)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5368 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6856,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u57 Z3021 57),(R (R (R Z4794 u12 12) u76 76) u90 90)⟩,⟨⟨Z889,(R Z5567 u93 93),Z889,Z889⟩,⟨Z2188,Z7145,Z2188,Z2188⟩,Z3415,Z4922⟩,⟨⟨Z1177,Z5996,Z1177,Z1177⟩,⟨(R u126 Z2394 126),(R Z7591 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3784,Z5031⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5288 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6602,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2836,Z4582⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5396 u90 90),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6894,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u121 Z3059 121),(R (R (R Z4823 u12 12) u76 76) u93 93)⟩,⟨⟨Z961,Z5630,Z961,Z961⟩,⟨Z2234,Z7244,Z2234,Z2234⟩,Z3550,(R Z4943 u90 90)⟩,⟨⟨(R Z1230 u84 84),Z6056,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2454,(R Z7744 u28 28),Z2454,Z2454⟩,Z3831,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5195 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1374,Z6248,Z1374,Z1374⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u71 Z328 71),(R (R Z5334 u90 90) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1726,Z6748,Z1726,Z1726⟩,(R u104 Z2914 104),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5447 u100 100),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z2083,(R Z6997 u28 28),Z2083,Z2083⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z1077,Z5754,Z1077,Z1077⟩,⟨Z2271,(R Z7420 u80 80),Z2271,Z2271⟩,Z3674,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5223 u93 93) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1455 30),(R Z6348 u80 80),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u116 Z2646 116),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R Z5353 u90 90) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1787 u3 3) u39 39),Z6794,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u121 Z2958 121),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5525 u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7078 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3351,(R (R (R Z4900 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z1127 u94 94),Z5956,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2345,Z7508,Z2345,Z2345⟩,Z3756,Z5002⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5243 u117 117),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1586,Z6484,Z1586,Z1586⟩,(R (R Z2744 u54 54) u61 61),(R Z4200 u93 93)⟩,⟨⟨Z535,(R Z5374 u90 90),Z535,Z535⟩,⟨(R (R Z1893 u5 5) u39 39),Z6866,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u57 Z3031 57),(R (R (R Z4798 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5577 u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2198,Z7155,Z2198,Z2198⟩,Z3500,Z4927⟩,⟨⟨(R (R Z1203 u8 8) u23 23),Z6004,(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨Z2407,Z7606,Z2407,Z2407⟩,Z3805,Z5039⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5313 u90 90) u93 93),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u1 Z1663 1),Z6642,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2856,Z4630⟩,⟨⟨(R u30 Z655 30),(R Z5410 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1957,Z6900,Z1957,Z1957⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z4839 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z968 u84 84),(R Z5661 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2239,(R Z7254 u28 28),Z2239,Z2239⟩,Z3613,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u57 Z1239 57),(R Z6112 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7763 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3854,(R (R Z5081 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5199 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1384,Z6266,Z1384,Z1384⟩,(R u116 Z2590 116),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5338 u90 90) u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1746,Z6753,Z1746,Z1746⟩,(R u116 (R u104 Z2923 104) 116),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5492,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u121 Z2112 121),Z7033,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3258 u128 128),(R (R (R Z4872 u12 12) u76 76) u117 117)⟩,⟨⟨Z1082,Z5800,Z1082,Z1082⟩,⟨(R (R Z2293 u76 76) u100 100),(R (R Z7445 u28 28) u80 80),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3708,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5228 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6404,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u116 Z2693 116),Z4092⟩,⟨⟨Z440,(R (R Z5358 u90 90) u100 100),Z440,Z440⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6808 u28 28),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u121 Z2962 121),(R (R (R Z4786 u12 12) u76 76) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5541 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2171,(R Z7097 u28 28),Z2171,Z2171⟩,Z3357,(R Z4906 u84 84)⟩,⟨⟨(R u71 Z1163 71),Z5964,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2380 126),Z7546,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3761,Z5010⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5256 u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1603 u79 79) u93 93),Z6532,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,(R u126 Z2813 126),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z599,(R Z5380 u90 90),Z599,Z599⟩,⟨(R Z1919 u103 103),(R Z6886 u80 80),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z3045 121),(R (R (R Z4815 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5588 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2219,Z7181,Z2219,Z2219⟩,Z3517,Z4934⟩,⟨⟨Z1210,Z6018,Z1210,Z1210⟩,⟨Z2430,Z7639,Z2430,Z2430⟩,Z3823,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨Z290,(R Z5319 u90 90),Z290,Z290⟩,⟨(R u65 Z1692 65),Z6715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2874 u103 103) u117 117),Z4702⟩,⟨⟨(R u30 Z664 30),(R Z5417 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u104 Z1965 104),Z6924,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R Z3120 u128 128),(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117)⟩,⟨⟨Z982,(R Z5685 u100 100),Z982,Z982⟩,⟨Z2243,Z7274,Z2243,Z2243⟩,Z3649,(R Z4952 u93 93)⟩,⟨⟨(R u121 Z1277 121),(R Z6176 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2491 104),Z7812,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3861,(R (R Z5105 u84 84) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19452 ok19452)
