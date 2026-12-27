import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36803 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 828753600967917590) (lf 90117)) (node (lf 26941055082509) (lf 8265006130714777223212) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9150666034429723279432) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 138004279984176) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 614411) (lf 1008906378532012043) (lf 127554489204768) (lf 614411)) (node (lf 1466531) (lf 7822338321638029361206) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 8412724221582542372950) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 8191020976244990836744) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256632915856606773254) (lf 1008923973335646294) (lf 7969876236634862157862) (lf 10256632915856606773254)) (node (lf 35738356260913) (lf 981896874993221690) (lf 35738356260913) (lf 35738356260913)) (node (lf 9224371956382669815962) (lf 1130512367248523272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 7969885227341442498568) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 954868679756480552) (lf 1044943977952362558) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 9150539929242110165056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1130514567479771162) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 7231799298206673846292) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597573) (lf 3219847) (lf 7305793441184017317910) (lf 1597573)) (node (lf 3154468903) (lf 112161729380396) (lf 3154468903) (lf 3154468903)) (node (lf 13758963857) (lf 117661435084876) (lf 13758963857) (lf 13758963857)) (node (lf 202317723713644) (lf 1130512370872401982) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 139271) (lf 125353654517818) (lf 999906875724562464) (lf 139271)) (node (lf 11437512784544503578662) (lf 8265105215404137693238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 1026940568922259546) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531562716496056) (lf 1044919785072312328) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139159) (lf 14630871130) (lf 855785096081817648) (lf 14564139159)) (node (lf 5033730115) (lf 1008923970718318650) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 792710508083281932) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 7231799293808627335180) (lf 3326231) (lf 3326231))) (node (node (lf 6644080675) (lf 963886874261880872) (lf 8781650087062056714310) (lf 6644080675)) (node (lf 48933166964745) (lf 8486511185782886891584) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 138003608223776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162443) (lf 999880487445233684) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 112159246352424) (lf 1071941381091754010) (lf 1409392645)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 13691076684) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 1130534361642156102) (lf 974965) (lf 974965))) (node (node (lf 783713206245867654) (lf 1116998269764829248) (lf 108863999754276) (lf 783713206245867654)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 9150621013826612281444) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 909801896485879816) (lf 2105581) (lf 2105581))) (node (node (lf 50031738740763) (lf 15436177510) (lf 8781541988576371720240) (lf 50031738740763)) (node (lf 55530505183301) (lf 1117019159478976570) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 138001058529300) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 891789696731185164) (lf 3260711) (lf 3260711))) (node (node (lf 56628540153895) (lf 125351439925288) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270217) (lf 136352327729216) (lf 14564270217) (lf 14564270217)) (node (lf 1117024664621465828) (lf 1130496976098770982) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277145) (lf 127555698065428) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122439) (lf 963864887317676076) (lf 1044939577489866778) (lf 1122439)) (node (lf 106114751783085) (lf 1116992771199549494) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 8855446078252865290324) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 6272523563778688778248) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 1035940073541779532) (lf 7453277330577507614758) (lf 1812127763)) (node (lf 1564735) (lf 1035933474257109050) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 138001460928574) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 8191147077034557440008) (lf 3252619) (lf 3252619))) (node (node (lf 4093911053) (lf 1116987273641295912) (lf 909835988728627270) (lf 4093911053)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 1130512368188047382) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7231916387398939181068) (lf 3359031) (lf 3359031))) (node (node (lf 58827831877675) (lf 100067101294636) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 963880278534307912) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742821) (lf 1130512369530224682) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 1044957169273520148) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286727) (lf 3424627) (lf 828755799991205910) (lf 286727)) (node (lf 90673421238059478307602444) (lf 9150449846254446313516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738445) (lf 8265096220299510841420) (lf 14832738445) (lf 14832738445)) (node (lf 62129856897071) (lf 138001461477438) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1663115) (lf 100064887128118) (lf 891809487940616224) (lf 1663115)) (node (lf 1507506) (lf 8412634131997808754742) (lf 1507506) (lf 1507506)) (node (lf 122610110881991) (lf 9150593984532266614870) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 675614713312362504) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 1080981567373705302) (lf 8191246172719034187814) (lf 84023517546408279781031942)) (node (lf 1441187619047702560) (lf 1080976068271767610) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241869901) (lf 138004279656456) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 7969903241739952013320) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 1035933474257109032) (lf 8781541999571487998020) (lf 12819095703)) (node (lf 118210990497987) (lf 8412679173491640680512) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012121219142) (lf 1130534358689366042) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195205) (lf 828747003763834900) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204363) (lf 3441021) (lf 7969885235038023893014) (lf 1204363)) (node (lf 7449468967) (lf 954857686116761644) (lf 7449468967) (lf 7449468967)) (node (lf 16175079625) (lf 119860458373196) (lf 16175079625) (lf 16175079625)) (node (lf 16175194345) (lf 1130525565012131902) (lf 16175194345) (lf 16175194345))) (node (node (lf 647199) (lf 136348770959418) (lf 999907975236206624) (lf 647199)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 126458467762266) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 101164196823048) (lf 1007707) (lf 1007707))) (node (node (lf 14564139145) (lf 15033491552) (lf 999900284157935664) (lf 14564139145)) (node (lf 13356277955) (lf 14362001466) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 1130512367516958732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 11476983971) (lf 1117009263874179112) (lf 1071984269159415896) (lf 11476983971)) (node (lf 1477229061188665352) (lf 123158187999296) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 9076870067985174806694) (lf 138000118136868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 8191102047635353419796) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 125353386082344) (lf 1044926383350136858) (lf 4630814725)) (node (lf 35737416605737) (lf 9150620983040286703660) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 1007715) (lf 1130534361910591562) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 918844284206678088) (lf 882809985133166628) (lf 3288473613)) (node (lf 34638710399003) (lf 1116992771199942710) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 131956697071716) (lf 16711885015) (lf 16711885015)) (node (lf 17249018097) (lf 7231871349203642138632) (lf 17249018097) (lf 17249018097))) (node (node (lf 981871590588432522) (lf 1138794) (lf 891817192172601406) (lf 981871590588432522)) (node (lf 97926681079912863791333380) (lf 868410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348640) (lf 1130522263658627092) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195179) (lf 855760899175383052) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120682653817520134) (lf 136347495776296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 1130507971215212582) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473755) (lf 7453367392674450538516) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 11543085067) (lf 8781623041275036631066) (lf 1122313)) (node (lf 132504104607917) (lf 7896071254737473241142) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 8855464092651374805076) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 7305541231908302716936) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 13691347020) (lf 882806693175001126) (lf 14161207443)) (node (lf 34638576148511) (lf 12885426234) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909840411) (lf 1130480481410842632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 891813890416492552) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998019837231116) (lf 100062672109608) (lf 1071965575314260038) (lf 10478164998019837231116)) (node (lf 8412670172896167502018) (lf 8412634137495366893632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 138004279771158) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 127555697999884) (lf 3391803) (lf 3391803))) (node (node (lf 90068884532267569981440010) (lf 954857684640153644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119860392116362) (lf 981894677043822664) (lf 119860392116362) (lf 119860392116362)) (node (lf 7584194637) (lf 138004279935018) (lf 7584194637) (lf 7584194637)) (node (lf 3506533) (lf 7231817313704694988822) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 1044931880639922198) (lf 286739)) (node (lf 1062946280693907596) (lf 109962706092076) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8855392030659290234956) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 138002266783818) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5167751181) (lf 12214255627) (lf 108863999754272) (lf 5167751181)) (node (lf 1499191) (lf 7896161326730020814902) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9150621006130030886998) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307144792) (lf 7231799291609604079624) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14429905047) (lf 14362435670) (lf 7305703380186586021930) (lf 14429905047)) (node (lf 141300197695665) (lf 981901273039798330) (lf 141300197695665) (lf 141300197695665)) (node (lf 794717) (lf 1130488178260787212) (lf 794717) (lf 794717)) (node (lf 3260687) (lf 1044957168468213768) (lf 3260687) (lf 3260687))) (node (node (lf 4362346527) (lf 954873077803057192) (lf 1044957172494745668) (lf 4362346527)) (node (lf 963880284776317062) (lf 9150548936441364922432) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407277777095) (lf 138000118136864) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227975) (lf 8191048004439824875540) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1044953870872805398) (lf 1597587)) (node (lf 12819243183) (lf 9150548925446248644652) (lf 12819243183) (lf 12819243183)) (node (lf 131955087179920) (lf 123158993305676) (lf 131955087179920) (lf 131955087179920)) (node (lf 16175177961) (lf 1130514570298343492) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187975) (lf 918839886428602432) (lf 101166210138148) (lf 1187975)) (node (lf 9076653869361651925142) (lf 981884781439172662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 131956025983066) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007709) (lf 909801896485847048) (lf 1007709) (lf 1007709))) (node (node (lf 972878684649324680) (lf 1117018060974129252) (lf 7305793455477668479024) (lf 972878684649324680)) (node (lf 13624729795) (lf 14630469690) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162911) (lf 1130534357749841932) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211553) (lf 7453178237092054122508) (lf 3211553) (lf 3211553))) (node (node (lf 15235113123) (lf 14362001448) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 1035933474525855808) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803303) (lf 104461859536932) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 7969759133148945661972) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 131950455947304) (lf 7305703371390492999706) (lf 10000375941)) (node (lf 62125695672337) (lf 9150666019036560490540) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 8855401042256591503444) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 999907975236206628) (lf 9731940489)) (node (lf 94905178124558541550665754) (lf 136351656640566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 136354877866086) (lf 14564368585) (lf 14564368585)) (node (lf 17248952513) (lf 1044926382142177288) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214813717) (lf 16107266160) (lf 127556101013566) (lf 2214813717)) (node (lf 117111747289283) (lf 7527172407557188288576) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821471) (lf 137998775877654) (lf 17248821471) (lf 17248821471)) (node (lf 3326251) (lf 7231871351402665394188) (lf 3326251) (lf 3326251))) (node (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 7896161336625625464904) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930564976683) (lf 1130522264866586662) (lf 59930564976683) (lf 59930564976683)) (node (lf 3318163) (lf 7453376399873705295892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605864921497911300) (lf 864791188308672523) (lf 108856349065248) (lf 79791760605864921497911300)) (node (lf 1080969475564880044) (lf 7822320307239519846454) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990909030104334484) (lf 1080980466318524500) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 1044912088490803208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220755) (lf 1026937272333533268) (lf 999900283486847014) (lf 1220755)) (node (lf 11732412989545260630046) (lf 1008916274136809530) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 104576584816600607743361050) (lf 137997836353544) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 1071957875511640072) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 105557411708968) (lf 127557845844056) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604253569890156580) (lf 1130494776270176282) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 7305793435686459179020) (lf 3244351) (lf 3244351))) (node (node (lf 95668988559498) (lf 94565114003500) (lf 95668988559498) (lf 95668988559498)) (node (lf 12249124504285601153092) (lf 8412724213885960978504) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 1130507971886301232) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 882787994900365334) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 972878684648833046) (lf 1106053)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8265105227498765598796) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235950) (lf 15570763899) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918813498284261508) (lf 112159514787898) (lf 130854232637472) (lf 918813498284261508)) (node (lf 34638307581975) (lf 8855392018564662329398) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 136353804124246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 1044917586049024008) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416376981) (lf 119856096428122) (lf 127555698245674) (lf 12416376981)) (node (lf 140750441922736) (lf 116555346772026) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101305051) (lf 747674511809495052) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 954875276826345512) (lf 8781560015069509140550) (lf 1335331)) (node (lf 1035945575395639430) (lf 981890278997311552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 138001863180320) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 855765297221861396) (lf 3408201) (lf 3408201)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 101165404782618) (lf 872488965)) (node (lf 16040452267) (lf 9150566939844758159404) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 125358016593996) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314353) (lf 1130534361507938372) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1433739) (lf 1008911878976176192) (lf 882802288551657508) (lf 1433739)) (node (lf 1515703) (lf 8412724203990356328502) (lf 1515703) (lf 1515703)) (node (lf 123709622509781) (lf 126458870415456) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020074998952721350716) (lf 765686706262540296) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6107160603) (lf 1080990363735162982) (lf 7453376415266868084784) (lf 6107160603)) (node (lf 15235375299) (lf 15033172026) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340830) (lf 137998641692692) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195173) (lf 747674506507845644) (lf 3195173) (lf 3195173))) (node (node (lf 10773096719422698307588) (lf 1035951066443415592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595147913) (lf 1116998268758081600) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 138002265882660) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424597) (lf 1044931880505704468) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 1105960) (lf 999900282681540634) (lf 73735)) (node (lf 91880723694654925561987088) (lf 900819985864540214) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974708232082422267924) (lf 119860995244116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 1187977) (lf 954875280248963148) (lf 1044928583178731558) (lf 1187977)) (node (lf 499771) (lf 963875879145439290) (lf 499771) (lf 499771)) (node (lf 16711885001) (lf 136355548954736) (lf 16711885001) (lf 16711885001)) (node (lf 3187075) (lf 7231916385199915925512) (lf 3187075) (lf 3187075))) (node (node (lf 1812111373) (lf 94561892663336) (lf 972885284000301124) (lf 1812111373)) (node (lf 125907840344261) (lf 8412616123096857378880) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 1130500273559961622) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 1044926382410612748) (lf 3211569) (lf 3211569))) (node (node (lf 22542605918217) (lf 7822239236948668891180) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 9150539933640156676168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 1130500274902138922) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440993) (lf 8191264177221939052564) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 954863185889493046) (lf 891803990382395424) (lf 1138699)) (node (lf 1080969475564863632) (lf 8412616117599299239990) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775720983) (lf 136353669906516) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 6493920521460625080328) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 14228185172) (lf 7969849215037097885734) (lf 14295408773)) (node (lf 105565935485086) (lf 1117002666804314170) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224371956933029675210) (lf 1130500272620437512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260681) (lf 7969876220142187741192) (lf 3260681) (lf 3260681))) (node (node (lf 4228112411) (lf 7114014760) (lf 130857454469230) (lf 4228112411)) (node (lf 56629748359235) (lf 8412670166292385923136) (lf 56629748359235) (lf 56629748359235)) (node (lf 1062977070778040516) (lf 138001058578458) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3375425) (lf 1044943974596919308) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131661) (lf 7527136367765052981292) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 125357748158536) (lf 13758980293) (lf 13758980293)) (node (lf 15906676941) (lf 972874284387729456) (lf 15906676941) (lf 15906676941)) (node (lf 3342703) (lf 792716001010810902) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 7010510428015306260502) (lf 155653)) (node (lf 59926672416805) (lf 8486367059599694495788) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832738501) (lf 131954818023496) (lf 14832738501) (lf 14832738501)) (node (lf 62129856929871) (lf 1130534360165761072) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155211) (lf 1008906381418037302) (lf 101166478606368) (lf 1155211)) (node (lf 1466515) (lf 7896125297933001785398) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 8486511197877514797142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1044916486537379848) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777031044682629126) (lf 1035945571099918422) (lf 1044942876830105638) (lf 10256777031044682629126)) (node (lf 35738356260897) (lf 1026932871938015290) (lf 35738356260897) (lf 35738356260897)) (node (lf 1810525) (lf 1130514566271811592) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 8191246156226359771144) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 963875879145439272) (lf 7453376426261984362564) (lf 10671579287)) (node (lf 98531217785703672605851654) (lf 116561118134336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365607) (lf 1130522264061280282) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522881) (lf 7305586274501646270484) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204359) (lf 3375485) (lf 7969876227838769135638) (lf 1204359)) (node (lf 4228243499) (lf 7896161321232462676012) (lf 4228243499) (lf 4228243499)) (node (lf 16175079629) (lf 8412697194487219961932) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792662171696) (lf 1130514569895690302) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 253969) (lf 7114014727) (lf 127556502716448) (lf 253969)) (node (lf 11437512784544503578646) (lf 8486466144289054965814) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 125358956118106) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058409375531192) (lf 74769206870024) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12416360585) (lf 1035951068658057312) (lf 882806693846089776) (lf 12416360585)) (node (lf 5033746499) (lf 1026938369496236090) (lf 5033746499) (lf 5033746499)) (node (lf 14832804045) (lf 1130500272888872972) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 7969669056758351577100) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 1008922871206674472) (lf 1071984267951456326) (lf 2886000675)) (node (lf 48933166948361) (lf 1008911876761583680) (lf 48933166948361) (lf 48933166948361)) (node (lf 8781695141208057757862) (lf 16846225440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195211) (lf 828753600833699860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 116557292929064) (lf 972862187813240858) (lf 2483134469)) (node (lf 1450033) (lf 1026915280154820652) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 9150666036628746534988) (lf 14698586323) (lf 14698586323)) (node (lf 1007735) (lf 1130522267282505802) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 12886007872) (lf 122058139484196) (lf 1187857)) (node (lf 1581241) (lf 125356540198966) (lf 1581241) (lf 1581241)) (node (lf 15101272279) (lf 1080989262411546724) (lf 15101272279) (lf 15101272279)) (node (lf 2105565) (lf 972852292208590856) (lf 2105565) (lf 2105565))) (node (node (lf 50031738707987) (lf 131950724382826) (lf 8191327243009885143088) (lf 50031738707987)) (node (lf 55531042054213) (lf 15435874362) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555800609) (lf 1130507970007253012) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309863) (lf 909804095509102604) (lf 3309863) (lf 3309863))) (node (node (lf 56628540137507) (lf 1117019159478976552) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012041) (lf 7822338331533634011208) (lf 15638012041) (lf 15638012041)) (node (lf 1080992019110461640) (lf 792724802137096230) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359067) (lf 7305766418486741418004) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 94567328989228) (lf 1044942876024799258) (lf 1237127)) (node (lf 132503030849709) (lf 12214288438) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 9150593983432754987092) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 112159515033676) (lf 7969786164642314584102) (lf 10134659219)) (node (lf 35738356244535) (lf 105560230330426) (lf 35738356244535) (lf 35738356244535)) (node (lf 51133398212635) (lf 138002266234954) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 1044931879700398088) (lf 3260675) (lf 3260675))) (node (node (lf 4093812749) (lf 11543085096) (lf 972886383511928902) (lf 4093812749)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1130514567211335702) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 8191147079233580695564) (lf 3408183) (lf 3408183))) (node (node (lf 90067113590792198824411146) (lf 864785690750566444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112163810721930) (lf 9150548940839411433544) (lf 112163810721930) (lf 112163810721930)) (node (lf 7315742797) (lf 1130514568553513002) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 1071984264596013076) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155659) (lf 3473779) (lf 828759098526138390) (lf 155659)) (node (lf 97318390292621) (lf 105564659515436) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906480269) (lf 8412670172889455689804) (lf 15906480269) (lf 15906480269)) (node (lf 61030076833871) (lf 107764488511556) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155085) (lf 1080963975456096310) (lf 972874282441244704) (lf 1155085)) (node (lf 12349489300) (lf 8855355989767643299894) (lf 12349489300) (lf 12349489300)) (node (lf 122610110881943) (lf 123159664394326) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264583256) (lf 6124994647185017716744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14429642899) (lf 1117010364392734806) (lf 1044943976341749798) (lf 14429642899)) (node (lf 1441187618913386528) (lf 1117004865827602490) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 761947) (lf 1130534357481406472) (lf 761947) (lf 761947)) (node (lf 3162383) (lf 1044946173351772168) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1116998268757737512) (lf 7969903274725300846660) (lf 14966579351)) (node (lf 127007083520195) (lf 8486466149786613104704) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400242012121219110) (lf 16844619808) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227973) (lf 7010456383720266088468) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 3473789) (lf 8191246163922941165590) (lf 1335435)) (node (lf 7449600047) (lf 9150539918246993887276) (lf 7449600047) (lf 7449600047)) (node (lf 16175079569) (lf 8412724216084984234060) (lf 16175079569) (lf 16175079569)) (node (lf 132507192074417) (lf 138004280098878) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647215) (lf 1105978) (lf 127556636950560) (lf 647215)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 1080983764853407834) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007675) (lf 855758700152094728) (lf 1007675) (lf 1007675))) (node (node (lf 101165137297544) (lf 15033171979) (lf 127555698294832) (lf 101165137297544)) (node (lf 13624713411) (lf 119853881704506) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393488019486) (lf 1130514566540247052) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 828747003226963980) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 1008923970718318632) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061188648968) (lf 1026926275271098432) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 132506789404901) (lf 96765278027812) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375437) (lf 1044926382947483668) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 126450682626059) (lf 828755800259641370) (lf 9463472261)) (node (lf 26941055115281) (lf 1080958476085968940) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 8412679184486756958292) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 138004280311896) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 963880280480464968) (lf 972885277557686308) (lf 2214731785)) (node (lf 34638576115739) (lf 12214681654) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709622493385) (lf 136354743648356) (lf 123709622493385) (lf 123709622493385)) (node (lf 17249018081) (lf 7305658325498614562824) (lf 17249018081) (lf 17249018081))) (node (node (lf 119857371897994) (lf 1117024658043895920) (lf 909831590682116158) (lf 119857371897994)) (node (lf 112713432342723) (lf 1117024657037197370) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401323098144) (lf 1130525562193559572) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244331) (lf 6272640659568023879692) (lf 3244331) (lf 3244331))) (node (node (lf 88859811120685952419553286) (lf 868392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 918844282260521032) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030211084363) (lf 1130511269750145062) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 8191237155624174780436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926016521) (lf 11543863340) (lf 91262015537184) (lf 40134926016521)) (node (lf 132503030833297) (lf 9150449851752004452406) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217476) (lf 9150611997831264501844) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 7453115184498247565320) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 963886877550231636) (lf 891813892429758502) (lf 12013756563)) (node (lf 96111964126363120197550110) (lf 918844280247222330) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033349713947) (lf 1130484879457419272) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 972878683709308936) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239884300) (lf 1080963973643681832) (lf 999910180299456586) (lf 10478164998020239884300)) (node (lf 7822338331541218279556) (lf 918839884214009920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 1130534358420930582) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440955) (lf 7305766414088694906892) (lf 3440955) (lf 3440955))) (node (node (lf 783720904639398026) (lf 981879282807029804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1679437) (lf 8855419050058031251528) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 1130534359763107882) (lf 7584194605) (lf 7584194605)) (node (lf 3539301) (lf 7305604289999667413014) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 855785094336987158) (lf 548883)) (node (lf 129753983303820) (lf 7822338316140471222316) (lf 129753983303820) (lf 129753983303820)) (node (lf 6375989323) (lf 9150539935839179931724) (lf 6375989323) (lf 6375989323)) (node (lf 16108085478) (lf 118759604789336) (lf 16108085478) (lf 16108085478))) (node (node (lf 81000834017446539126980612) (lf 12214951990) (lf 118759604551712) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 8265096208204882935862) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061571270) (lf 126458199326806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 7305586267904576503816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 118209782210711) (lf 1008926172627337306) (lf 891813892698193962) (lf 118209782210711)) (node (lf 106115624272048) (lf 1008922871206674490) (lf 106115624272048) (lf 106115624272048)) (node (lf 6241820749) (lf 76974068596748) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 1071984263790706696) (lf 3293455) (lf 3293455))) (node (node (lf 4362346513) (lf 1026930672914726952) (lf 7969903275824812474438) (lf 4362346513)) (node (lf 1035937878814244998) (lf 117660629778496) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777063) (lf 138000520839200) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260743) (lf 8781343814799604269076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 9060024331) (lf 84664811520026) (lf 1597603)) (node (lf 16040468655) (lf 117659287601196) (lf 16040468655) (lf 16040468655)) (node (lf 131956429389968) (lf 1026932872340865100) (lf 131956429389968) (lf 131956429389968)) (node (lf 132507057856689) (lf 1130522266879852612) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302673) (lf 954868683447631936) (lf 891803990382395428) (lf 1302673)) (node (lf 9076626847213796245654) (lf 8855419040162426601526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 136354072559706) (lf 66526963769417) (lf 66526963769417)) (node (lf 893021) (lf 972852292208558088) (lf 893021) (lf 893021))) (node (node (lf 118759605059720) (lf 15301640203) (lf 7969876242132420296752) (lf 118759605059720)) (node (lf 14161600707) (lf 1026943867054456890) (lf 14161600707) (lf 14161600707)) (node (lf 123160269373654) (lf 1130485979774369812) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244321) (lf 7969687071156861091852) (lf 3244321) (lf 3244321))) (node (node (lf 1017911383730471075) (lf 119853881704488) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 15638012103) (lf 9150620994035402981440) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 138001460477988) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490125) (lf 1044928581970771988) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 131950724382760) (lf 855785094605422618) (lf 13221601413)) (node (lf 35737416572945) (lf 131952938975276) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972254741) (lf 9150548947436481200212) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 138004683096174) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 109960491778120) (lf 1071965570347876388) (lf 11879456909)) (node (lf 94905178115550791936065562) (lf 900825483422728250) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885013) (lf 1117024657037197418) (lf 16711885013) (lf 16711885013)) (node (lf 17248821441) (lf 6494019600652427411464) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214813709) (lf 16644104312) (lf 1071961177267748926) (lf 2214813709)) (node (lf 125907840311491) (lf 7822320312737077985344) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305049) (lf 137998775910422) (lf 15101305049) (lf 15101305049)) (node (lf 3457325) (lf 7305658327697637818380) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981061849222) (lf 819749694074175532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 8043735289215570313288) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 1130525563401519142) (lf 61030076801099) (lf 61030076801099)) (node (lf 3342687) (lf 8191246162823429537812) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205152083120300038) (lf 864791193341919286) (lf 792724797103849504) (lf 9740205152083120300038)) (node (lf 1080961229026328720) (lf 7896107283534492270646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990910679573102740) (lf 1117009263874359380) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147447) (lf 5534689829625983565832) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 1035944471588290644) (lf 127555698212902) (lf 14295408787)) (node (lf 864796144030826654) (lf 1026930672914726970) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 121510733373595) (lf 137997836386312) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 7305766411889671651336) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 116553870164008) (lf 1071975470918910040) (lf 4228128799)) (node (lf 8412670172896167501956) (lf 7896161332227578953792) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076771388835266596) (lf 765696606900404250) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 7969876222341210996748) (lf 3277119) (lf 3277119))) (node (node (lf 1417261) (lf 1116987273641410604) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 9150593976835685220424) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177957) (lf 1130511270421233712) (lf 16175177957) (lf 16175177957)) (node (lf 3457387) (lf 891795194289324054) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 999900282413105174) (lf 1138821)) (node (lf 3288719399) (lf 918828889097732140) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8412679180088710447180) (lf 7449862223) (lf 7449862223)) (node (lf 16040902830) (lf 16846225592) (lf 16040902830) (lf 16040902830))) (node (node (lf 7527046280383705464964) (lf 116557561364538) (lf 891817184522125344) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 9150539923744552026166) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076798002144061472918) (lf 1008926170412744794) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315186392) (lf 693629111553441800) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563860629) (lf 1117012563415990362) (lf 7305793452179133595690) (lf 14563860629)) (node (lf 140750441873584) (lf 1080980466318344250) (lf 140750441873584) (lf 140750441873584)) (node (lf 14832853205) (lf 747674512212148236) (lf 14832853205) (lf 14832853205)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 1026932871938015272) (lf 8191327255104513048646) (lf 2617548835)) (node (lf 1646665) (lf 9150566950839874437184) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 138001997414432) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424585) (lf 891794094777696276) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 136348502523915) (lf 855768595756744730) (lf 1409359877)) (node (lf 12819226791) (lf 119858310889516) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 9150621000632472748108) (lf 6107603027) (lf 6107603027)) (node (lf 16175145137) (lf 1130514570432561222) (lf 16175145137) (lf 16175145137))) (node (node (lf 1302663) (lf 1026926277485690944) (lf 891809487940616228) (lf 1302663)) (node (lf 16711622839) (lf 8486511180285328752694) (lf 16711622839) (lf 16711622839)) (node (lf 119311441764553) (lf 1080987063388291168) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105595) (lf 101164196855816) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 1117019160485757030) (lf 7969885249331675054128) (lf 3959644179)) (node (lf 8338874188302428700867) (lf 125351439925306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610177982622) (lf 1130494775867523092) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162407) (lf 792710503452639244) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 123152416636968) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 12885770304) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 138003608223780) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473749) (lf 882806691967041556) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 327691) (lf 1071957876719599642) (lf 188423)) (node (lf 91882494582086001678942224) (lf 981884780365168694) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726246480931749908) (lf 8412724220483030745172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 630578716770140168) (lf 2056403) (lf 2056403))) (node (node (lf 1450129) (lf 954875280517398604) (lf 8781415882289246978086) (lf 1450129)) (node (lf 4362575917) (lf 981890277923356730) (lf 4362575917) (lf 4362575917)) (node (lf 9150593986187843240136) (lf 137998776573974) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3195139) (lf 7305703361494888349704) (lf 3195139) (lf 3195139))) (node (node (lf 4093861901) (lf 864785690750451752) (lf 999906881764573252) (lf 4093861901)) (node (lf 125908377215173) (lf 900825485704495168) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 138001058545686) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 828755799320117260) (lf 3244337) (lf 3244337))) (node (node (lf 26940786663433) (lf 8264961094718503436332) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385855918090) (lf 116561655005256) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609034) (lf 138001058709546) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473761) (lf 1044946174157078548) (lf 3473761) (lf 3473761)))) (node (node (node (lf 106507) (lf 963870384875814966) (lf 909818389160312864) (lf 106507)) (node (lf 1466419) (lf 8855337975369133785142) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 981902373625217110) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7305577260705321746440) (lf 16712130791) (lf 16712130791))) (node (node (lf 1745045) (lf 14227767307) (lf 1044939578295173158) (lf 1745045)) (node (lf 864796144030826654) (lf 13422362682) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675162) (lf 138001058430984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 8191237149027105013768) (lf 3293449) (lf 3293449))) (node (node (lf 6375596059) (lf 131948912001064) (lf 7305793463174249873470) (lf 6375596059)) (node (lf 47834058006599) (lf 8486457142587358347328) (lf 47834058006599) (lf 47834058006599)) (node (lf 129757943210210) (lf 1130507970409906202) (lf 129757943210210) (lf 129757943210210)) (node (lf 3408193) (lf 8191327223218675843084) (lf 3408193) (lf 3408193))) (node (node (lf 59926672416811) (lf 7822284272944942678060) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832738507) (lf 126457259802696) (lf 14832738507) (lf 14832738507)) (node (lf 15906676909) (lf 972874284790382640) (lf 15906676909) (lf 15906676909)) (node (lf 3375473) (lf 891795194289356822) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 7305658333195195957270) (lf 286725)) (node (lf 90673421238059478307651620) (lf 864785693569187884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480325) (lf 136352864600136) (lf 15906480325) (lf 15906480325)) (node (lf 62129856929839) (lf 104465953628222) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 1026920779927552054) (lf 891806189405683744) (lf 1269899)) (node (lf 12282388643) (lf 8043699250522946633782) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1008923971389489238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 8781316786604770230280) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044239291965458) (lf 1035945568885194763) (lf 7453376409769309945894) (lf 10256777044239291965458)) (node (lf 35738356162593) (lf 1035940071326974010) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321755) (lf 1130522262853320712) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 1044943974328483848) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 981890277923356712) (lf 8191246189211708604484) (lf 12819095707)) (node (lf 98531217821735768226848774) (lf 8043744292016778559552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65428391780391) (lf 1130525562596212762) (lf 65428391780391) (lf 65428391780391)) (node (lf 3547567) (lf 1044917586854330388) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1044942875756363798) (lf 1335431)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 15101173905) (lf 981896876067078220) (lf 15101173905) (lf 15101173905)) (node (lf 202317723713584) (lf 1130522266477199422) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 385041) (lf 9060565050) (lf 909835981346619424) (lf 385041)) (node (lf 105015777091751) (lf 8855401025763917086774) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 1035947768177016922) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 747672307484590088) (lf 2056315) (lf 2056315))) (node (node (lf 14563844233) (lf 123154631311456) (lf 891813893100847152) (lf 14563844233)) (node (lf 5570617411) (lf 1080981565829988410) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 1130507969470382092) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1044917586317459468) (lf 3375389) (lf 3375389))) (node (node (lf 3422871587) (lf 1026937269984591912) (lf 1044953874362466378) (lf 3422871587)) (node (lf 1477229061188665412) (lf 8855446067257749012544) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 9076843046387410583718) (lf 138004682096672) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244363) (lf 7231871355800711905300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 117656804573224) (lf 828753601236353050) (lf 4630618117)) (node (lf 26941189365801) (lf 9150611975841031946284) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916739) (lf 131955086458956) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 12885426187) (lf 15570763812) (lf 1140957193)) (node (lf 16711688377) (lf 9150620988537844842550) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043081) (lf 15301689444) (lf 136903762043081) (lf 136903762043081)) (node (lf 1941725) (lf 6272640657369000624136) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 136348770959466) (lf 1044953872617635888) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 131948912394298) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 1130512368053829652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 747674506507878412) (lf 3326247) (lf 3326247))) (node (node (lf 88858040197222780681601030) (lf 15435874344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906121) (lf 7896125307828606435400) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 1130500274633703462) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391835) (lf 1044939577087213588) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 1080958477897957420) (lf 7969885237237047148570) (lf 1368199)) (node (lf 132504104607919) (lf 7379562420672666271798) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237781) (lf 123159530176596) (lf 121510599237781) (lf 121510599237781)) (node (lf 1126035161941164210) (lf 828739306377019400) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403094675) (lf 1117004866834595916) (lf 8191147093527231856678) (lf 10403094675)) (node (lf 35738356211759) (lf 1080969471201902650) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909905995) (lf 138003608412254) (lf 52232909905995) (lf 52232909905995)) (node (lf 3285391) (lf 855785093397463048) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020239933460) (lf 864791188308672552) (lf 999907981276201030) (lf 10478164998020239933460)) (node (lf 125907840311429) (lf 8043699256020504772672) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1130522263792844822) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 855785093665898508) (lf 3424567) (lf 3424567))) (node (node (lf 90068884478223274941366282) (lf 900814488306401324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119860459298954) (lf 117661166649416) (lf 119860459298954) (lf 119860459298954)) (node (lf 7315742765) (lf 1130522265135022122) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 6125012669280108625942) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286731) (lf 3539315) (lf 7305703369191469744150) (lf 286731)) (node (lf 130304007577741) (lf 7527172396562072010796) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 8486457149184428113996) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 107764488560708) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740152582149) (lf 1116992772206690358) (lf 104465953177632) (lf 24740152582149)) (node (lf 1458324) (lf 9150503894947532996662) (lf 1458324) (lf 1458324)) (node (lf 135804250415303) (lf 1026938369899003990) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307161204) (lf 6493929528659879837704) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12282224791) (lf 14362402902) (lf 8191327237512327004198) (lf 12282224791)) (node (lf 106115691389105) (lf 13690830906) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321749) (lf 1130484879725854732) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 8191327221019652587528) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 12885426216) (lf 8191327254005001420868) (lf 14966841503)) (node (lf 127008023060679) (lf 963875880487796800) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400238163494748198) (lf 91267719807008) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162439) (lf 7231817312605183361044) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1044943975268007958) (lf 1597579)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 131956429390024) (lf 1008918473831350348) (lf 131956429390024) (lf 131956429390024)) (node (lf 17248952559) (lf 1130534361105285182) (lf 17248952559) (lf 17248952559))) (node (node (lf 81605370723245044590002182) (lf 475147) (lf 1071965570347876384) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 8412697182392592056374) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1117012562409242714) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 882780298318970888) (lf 2056411) (lf 2056411))) (node (node (lf 118757323341960) (lf 15033524320) (lf 7969849220534656024624) (lf 118757323341960)) (node (lf 14161584323) (lf 1080983764853276730) (lf 14161584323) (lf 14161584323)) (node (lf 12913148743045081579550) (lf 1130525561656688652) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522845) (lf 7010456379322219577356) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 117654858416168) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 8855464081656258527296) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 138000520839204) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391821) (lf 8781397857995132813332) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 126453166161960) (lf 7453250302382673575962) (lf 10000343173)) (node (lf 62125695672361) (lf 1116987273641803820) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569923) (lf 8486466160781729382484) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1130534362850115672) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1008916276754251848) (lf 909835981346619428) (lf 3288473609)) (node (lf 34638576050203) (lf 9150666024534118629430) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 1117019159479009382) (lf 15101272277) (lf 15101272277)) (node (lf 17249018049) (lf 7453232278088559411208) (lf 17249018049) (lf 17249018049))) (node (node (lf 119857170497674) (lf 16107233392) (lf 972881985465417790) (lf 119857170497674)) (node (lf 117111478853827) (lf 16107044922) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101321437) (lf 1130534358286712852) (lf 15101321437) (lf 15101321437)) (node (lf 3260715) (lf 828753600296828940) (lf 3260715) (lf 3260715))) (node (node (lf 88859811120685952352403462) (lf 1117024657037197352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 9150503904843137646664) (lf 58829174317131) (lf 58829174317131)) (node (lf 61030211084331) (lf 1130512369261789222) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539291) (lf 1044942875622146068) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740061023700435124228) (lf 100059450884103) (lf 96760244764704) (lf 9740061023700435124228)) (node (lf 132504104607889) (lf 105565330604086) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573217428) (lf 125358553464916) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 7969624018563054534664) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 981901276328181844) (lf 909828290939273254) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 954873077803057210) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 104576584825608357357961290) (lf 1130485978969063432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 999900281473581064) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1116992771199516712) (lf 127556906319946) (lf 1302559)) (node (lf 8412634141899923931268) (lf 8855355995265201438784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426180) (lf 137999044313114) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506491) (lf 8191210129628363997196) (lf 3506491) (lf 3506491))) (node (node (lf 95669055742090) (lf 1008900880973905964) (lf 95669055742090) (lf 95669055742090)) (node (lf 42336231399437) (lf 9150566955237920948296) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 138001058758704) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 747680004065984534) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 882806692101259286) (lf 548899)) (node (lf 129754184654988) (lf 7896125292435443646508) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449731147) (lf 116561923440716) (lf 7449731147) (lf 7449731147)) (node (lf 131957436235950) (lf 138003206307928) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552835717) (lf 105557411708935) (lf 122058139484192) (lf 112711552835717)) (node (lf 34638307680279) (lf 8412670160794827784246) (lf 34638307680279) (lf 34638307680279)) (node (lf 8191327264458147414166) (lf 1117010363385987158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 7969669054559328321544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7896026205551422750854) (lf 1035947770391609434) (lf 909828291207708714) (lf 7896026205551422750854)) (node (lf 1153027620231119024) (lf 1026937269984591930) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 761941) (lf 137998104789004) (lf 761941) (lf 761941)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 6510092321) (lf 1117002666804314152) (lf 8191264204709729747014) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 8265123235300205346880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 16845832224) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293511) (lf 747678904554356756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 94567060045835) (lf 747682203089240090) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 981879283881033772) (lf 11745452199) (lf 11745452199)) (node (lf 131956429357200) (lf 8855464088253328293964) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175177905) (lf 1130525565414785092) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433745) (lf 963875882433953856) (lf 972868784883023908) (lf 1433745)) (node (lf 9076653868811560468630) (lf 9150566945342316298294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210438565960) (lf 1026943867457142880) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 892989) (lf 999873890375434248) (lf 892989) (lf 892989))) (node (node (lf 118759605043336) (lf 15301959780) (lf 8191237171017337569328) (lf 118759605043336)) (node (lf 15235342531) (lf 123152416636986) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708973726) (lf 1130488178797658132) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277089) (lf 8781343810401557757964) (lf 3277089) (lf 3277089))) (node (node (lf 55528088969251) (lf 1117012562409111592) (lf 55528088969251) (lf 55528088969251)) (node (lf 13490512009) (lf 126456722931776) (lf 13490512009) (lf 13490512009)) (node (lf 136904835915977) (lf 138001863180324) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 7231916391796985692180) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 136348502523944) (lf 882806692369694746) (lf 13221666949)) (node (lf 62126769446953) (lf 136350985551916) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762974726248130400632900) (lf 117661971955796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 1187981) (lf 13422878792) (lf 999917870841004068) (lf 1187981)) (node (lf 4362575931) (lf 918839882200645690) (lf 4362575931) (lf 4362575931)) (node (lf 15101272265) (lf 16107044970) (lf 15101272265) (lf 15101272265)) (node (lf 1157561459784024256) (lf 7305676339897124077576) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 4093911067) (lf 16643981323) (lf 891820490707484740) (lf 4093911067)) (node (lf 125908377182403) (lf 7896107289032050409536) (lf 125908377182403) (lf 125908377182403)) (node (lf 17248821465) (lf 1130494776001740822) (lf 17248821465) (lf 17248821465)) (node (lf 3522861) (lf 7453232280287582666764) (lf 3522861) (lf 3522861))) (node (node (lf 1035927981531652230) (lf 7084369473998944649260) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 8265096218100487585864) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 138004279902246) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375457) (lf 1044943975133790228) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490004101) (lf 900819990360948790) (lf 101166210138144) (lf 13490004101)) (node (lf 8855301943827497320592) (lf 8043681236124437119030) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 14227947604) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 666607513789169672) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 116557561544788) (lf 1071957877524906022) (lf 14295408787)) (node (lf 105565935550638) (lf 109958276907066) (lf 105565935550638) (lf 105565935550638)) (node (lf 122610245066907) (lf 1130494775062216712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 7305793433487435923464) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 119852807700520) (lf 127558248497246) (lf 6375612447)) (node (lf 1630279) (lf 8043735284817523802176) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 1130496975293464602) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309887) (lf 1044942875085275148) (lf 3309887) (lf 3309887))) (node (node (lf 26941055131685) (lf 11543199788) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939107644646129676) (lf 123158724870216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 1130512369932877872) (lf 16175177933) (lf 16175177933)) (node (lf 3285391) (lf 972859988789952534) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 127555698081814) (lf 1204357)) (node (lf 4228259887) (lf 8855355984270085161004) (lf 4228259887) (lf 4228259887)) (node (lf 15101173961) (lf 8855401037858544992332) (lf 15101173961) (lf 15101173961)) (node (lf 1974385) (lf 138004682702958) (lf 1974385) (lf 1974385))) (node (node (lf 918828891648401546) (lf 117656804573242) (lf 891820483057057824) (lf 918828891648401546)) (node (lf 65425170161687) (lf 116560447045686) (lf 65425170161687) (lf 65425170161687)) (node (lf 9076798001593970114710) (lf 9150593986731289870426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315186360) (lf 828747002958528520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416376969) (lf 14630838362) (lf 7969876238833885413418) (lf 12416376969)) (node (lf 1597507) (lf 1117009263874179130) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 1130494775330652172) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 8191020978444014092300) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 1117004865827602472) (lf 1044953874094030918) (lf 2885984291)) (node (lf 48933166964805) (lf 119859653066816) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 138002265882656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457353) (lf 999880487445200916) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 94567060045864) (lf 891797393312579610) (lf 2483101701)) (node (lf 16040452263) (lf 8412724198492798189612) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 1080976068272013388) (lf 5704933395) (lf 5704933395)) (node (lf 17248952497) (lf 1130525565549002822) (lf 17248952497) (lf 17248952497))) (node (node (lf 1433735) (lf 105560230330375) (lf 972874282441244708) (lf 1433735)) (node (lf 12953526455) (lf 1008906379203444790) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043093) (lf 15033253984) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 882780298319003656) (lf 2056429) (lf 2056429))) (node (node (lf 6107127827) (lf 15436144742) (lf 8191246178216592326704) (lf 6107127827)) (node (lf 1613893) (lf 15301640250) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1130496974890811412) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 101164465258508) (lf 3211559) (lf 3211559))) (node (node (lf 30239321546787) (lf 15033172008) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490495625) (lf 9150666030031676768320) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803273) (lf 16846225444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490133) (lf 891813891221798932) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 1138728) (lf 7305766421785276301338) (lf 319495)) (node (lf 91882494649641645491191824) (lf 1035927976698921014) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 102762974726248130400518164) (lf 8486511196778003169364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 630578717038575624) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 963882479503720524) (lf 828759099599880230) (lf 1204243)) (node (lf 532541) (lf 1008911876090232890) (lf 532541) (lf 532541)) (node (lf 1794139) (lf 137999045009434) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 7453277314084833198088) (lf 3219847) (lf 3219847))) (node (node (lf 2214764557) (lf 1035922479140667432) (lf 127556503666756) (lf 2214764557)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 1130507970141470742) (lf 7181492323) (lf 7181492323)) (node (lf 3260721) (lf 7453250294686092181516) (lf 3260721) (lf 3260721))) (node (node (lf 26940786647049) (lf 8855256905078282829868) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 8265105225299742343240) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1130507971483648042) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 8191327227616722354196) (lf 3490145) (lf 3490145)))) (node (node (node (lf 221195) (lf 963870385144250422) (lf 972868784883023904) (lf 221195)) (node (lf 3959873587) (lf 9150485880549023481910) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 9150566962934502342742) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 7453151213295266594824) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408773) (lf 14228217940) (lf 8781505954281794551846) (lf 14295408773)) (node (lf 105015575691422) (lf 954875276826345530) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224371956933029609626) (lf 1130507969201946632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 1044942874816839688) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 136347495383080) (lf 8191237178713918963774) (lf 4228112407)) (node (lf 56630151028807) (lf 954868681233039424) (lf 56630151028807) (lf 56630151028807)) (node (lf 129757741859012) (lf 1130511268944838682) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440961) (lf 1044953870201716748) (lf 3440961) (lf 3440961))) (node (node (lf 24741897609229) (lf 7896071249239915102252) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906480331) (lf 1117002666804592712) (lf 15906480331) (lf 15906480331)) (node (lf 15906480301) (lf 1130522265537675312) (lf 15906480301) (lf 15906480301)) (node (lf 3408241) (lf 972859988789985302) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 7969741119849947774998) (lf 548869)) (node (lf 90673421238059478307651596) (lf 8855301941074556616748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758931085) (lf 7896161338824648720460) (lf 13758931085) (lf 13758931085)) (node (lf 62129856897103) (lf 104465953677374) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1400971) (lf 1035927979182309430) (lf 882802288551657504) (lf 1400971)) (node (lf 12416606357) (lf 8265060179407863906358) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 8855446079352376918102) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117028512710705334) (lf 675614713043927048) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10256777044239291965446) (lf 117657073172566) (lf 7969885243834116915238) (lf 10256777044239291965446)) (node (lf 1441187619047702576) (lf 112157300195386) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869909) (lf 1130525561388253192) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 8781541966586139164680) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1008911876090232872) (lf 1044943978355015748) (lf 14966579355)) (node (lf 98531217821735768159698950) (lf 8265105220901695832128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 138004279803930) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 6272586620770541846548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597575) (lf 3416479) (lf 7453376400973216923670) (lf 1597575)) (node (lf 4228243495) (lf 8412670155297269645356) (lf 4228243495) (lf 4228243495)) (node (lf 16174915729) (lf 9150566957436944203852) (lf 16174915729) (lf 16174915729)) (node (lf 202317723697200) (lf 999903578733396030) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 385055) (lf 9329000506) (lf 972886377069330464) (lf 385055)) (node (lf 105015777091735) (lf 9150548930943806783542) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 9150621008329054142554) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007723) (lf 792708304429383688) (lf 1007723) (lf 1007723))) (node (node (lf 14564139157) (lf 1117015861950873696) (lf 972878686393663536) (lf 14564139157)) (node (lf 6644359235) (lf 1117010363385823290) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034775) (lf 1130511268005314572) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773))) (node (node (lf 6644097059) (lf 116555346772008) (lf 1044957173836922968) (lf 6644097059)) (node (lf 12101460469257547055112) (lf 9150593972437638709312) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9076870068535266164902) (lf 137999849668644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293515) (lf 7305658332095684329492) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 123154362794024) (lf 7305658335394219212826) (lf 4630683653)) (node (lf 35737416622121) (lf 125355869110316) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 136353133035596) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 138004280197194) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 12886040640) (lf 130854232637476) (lf 2214731789)) (node (lf 2039993) (lf 126456051843126) (lf 2039993) (lf 2039993)) (node (lf 14564384969) (lf 9150666049822886068324) (lf 14564384969) (lf 14564384969)) (node (lf 140754267504860) (lf 828753600028393480) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 86871821664394) (lf 1106026) (lf 882809992917844030) (lf 86871821664394)) (node (lf 97926090784102505085681668) (lf 136347495776314) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517664) (lf 1130514567077117972) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162411) (lf 792710503452672012) (lf 3162411) (lf 3162411))) (node (node (lf 88859811084653856798556166) (lf 131948912394280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262138234951729288) (lf 8043699260418551283784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621465800) (lf 138001058676774) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440987) (lf 7305793440084505690132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 1116987274916986924) (lf 7969903251635556663322) (lf 1630343)) (node (lf 106114751766673) (lf 7822284278442500816950) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 1026937270387376212) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 7231754255613330292744) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 13691314252) (lf 855785095410728998) (lf 10403111059)) (node (lf 34638576148527) (lf 1116998268757737530) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905947) (lf 138004682154094) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 882806691161735176) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020239933452) (lf 954863182198259752) (lf 127556637884486) (lf 10478164998020239933452)) (node (lf 125908377182341) (lf 8265060184905422045248) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1130525562327777302) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 891813890684928012) (lf 3359035) (lf 3359035))) (node (node (lf 90068884532267570048622602) (lf 918828887084318764) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981896882577490058) (lf 8412697192288196706376) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194661) (lf 1130525563669954602) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 828747003898052630) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 7969786155846221561878) (lf 548875)) (node (lf 129754184655018) (lf 900814490588217388) (lf 129754184655018) (lf 129754184655018)) (node (lf 8707854107422429315212) (lf 954875278302806092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666798638) (lf 138001998348358) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3020038157) (lf 12214919222) (lf 107764488110112) (lf 3020038157)) (node (lf 1507476) (lf 112162400469046) (lf 1507476) (lf 1507476)) (node (lf 119311441649815) (lf 125358687682646) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583256) (lf 828744803935240200) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14429708439) (lf 14362001419) (lf 1044953871946547238) (lf 14429708439)) (node (lf 141300197744817) (lf 963886874261880890) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 1130485979237498892) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 1044953869933281288) (lf 3244303) (lf 3244303))) (node (node (lf 999903581552459926) (lf 918844280247222312) (lf 1044953873959813188) (lf 999903581552459926)) (node (lf 127008023044291) (lf 8855401031261475225664) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608643271) (lf 137999849668640) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211591) (lf 7969687075554907602964) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3539325) (lf 8191327228716233981974) (lf 1335443)) (node (lf 11879702695) (lf 8265105209906579554348) (lf 11879702695) (lf 11879702695)) (node (lf 123158994157712) (lf 8855446073854818779212) (lf 123158994157712) (lf 123158994157712)) (node (lf 16175194289) (lf 1130512371275055172) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 1138746) (lf 999917870841004064) (lf 1187979)) (node (lf 9076653869361651925158) (lf 8486484158687564480566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 14630600794) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007725) (lf 891787497707929608) (lf 1007725) (lf 1007725))) (node (node (lf 118759605059732) (lf 1035953267681312868) (lf 8781505959779352690736) (lf 118759605059732)) (node (lf 15235326147) (lf 1117012562409111610) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195735) (lf 138004279689228) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 7305604284502109274124) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 1117010363385823272) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147973) (lf 125357211287616) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608659657) (lf 16845832228) (lf 128108608659657) (lf 128108608659657)) (node (lf 3440973) (lf 7231889370199221420052) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221568645) (lf 9329000488) (lf 7969759136447480545306) (lf 13221568645)) (node (lf 62126769446957) (lf 11543593004) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 963886875604074580) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 138004280361054) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288604689) (lf 1026930675263766600) (lf 972886377069330468) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 131953610063926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762026697) (lf 9150666050922397696102) (lf 136903762026697) (lf 136903762026697)) (node (lf 17248952545) (lf 7969741112153366380552) (lf 17248952545) (lf 17248952545))) (node (node (lf 981871590588432522) (lf 16107044875) (lf 999903583229689918) (lf 981871590588432522)) (node (lf 125907571876035) (lf 16643981370) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101321433) (lf 1130488178931875862) (lf 15101321433) (lf 15101321433)) (node (lf 3309867) (lf 7010510422517748121612) (lf 3309867) (lf 3309867))) (node (node (lf 819750800901554310) (lf 16107044904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 112163608428616) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930565173291) (lf 1130514568285077542) (lf 59930565173291) (lf 59930565173291)) (node (lf 3277151) (lf 8781532965983954173972) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9740205138888510980100) (lf 100064886734902) (lf 104457765683232) (lf 9740205138888510980100)) (node (lf 864788446912544912) (lf 7527172402059630149686) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 972894631594852500) (lf 9150621005030519259220) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 8190984947447971807240) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 972878685722574886) (lf 1220629)) (node (lf 11732417495893667069982) (lf 981894675969933370) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 104576584825608357357961242) (lf 1130488177992351752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 127555697967112) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 12214255656) (lf 999917876880851032) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 9150503900445091135552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604257418382426148) (lf 137999044345882) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522875) (lf 1044939576550342668) (lf 3522875) (lf 3522875))) (node (node (lf 94569476931722) (lf 1026915279751823404) (lf 94569476931722) (lf 94569476931722)) (node (lf 59928551710733) (lf 119860189937736) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693613) (lf 855780694075883568) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 101165136347158) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 891813891356016662) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 8043744298613848326220) (lf 6375989319) (lf 6375989319)) (node (lf 16108085422) (lf 138003608961118) (lf 16108085422) (lf 16108085422))) (node (node (lf 774698310208405636) (lf 105562444922938) (lf 15570763808) (lf 774698310208405636)) (node (lf 30239992635415) (lf 8486457137089800208438) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 14362165334) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 8191029983444245594120) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659209) (lf 119853881704455) (lf 972878685991010346) (lf 10134659209)) (node (lf 140750441922744) (lf 1035944469373550650) (lf 140750441922744) (lf 140750441922744)) (node (lf 761933) (lf 137998104821772) (lf 761933) (lf 761933)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 10625756967207516225552) (lf 13422362664) (lf 1044946177512521798) (lf 10625756967207516225552)) (node (lf 1035945575462789254) (lf 8412697187890150195264) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608413863) (lf 138001460477984) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 101165002129428) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 117656804573195) (lf 765696601867157530) (lf 1089541)) (node (lf 12819226795) (lf 8855419034664868462636) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 9150611993433217990732) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 138004280148036) (lf 17248952553) (lf 17248952553))) (node (node (lf 1302667) (lf 981890281211904064) (lf 101166881308708) (lf 1302667)) (node (lf 12953526455) (lf 119858981978166) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987498056) (lf 125359358771296) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 761917) (lf 127552475889672) (lf 761917) (lf 761917))) (node (node (lf 1269787) (lf 126453166194790) (lf 1044942877501194288) (lf 1269787)) (node (lf 14161633475) (lf 1117015860944044090) (lf 14161633475) (lf 14161633475)) (node (lf 123160269373598) (lf 137998641659924) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178789) (lf 76968230125580) (lf 3178789) (lf 3178789))) (node (node (lf 55528357437477) (lf 14630469672) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107668906183) (lf 1080969471202246720) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803301) (lf 138001997414436) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391829) (lf 7305703368091958116372) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 136347495235595) (lf 972878684917268506) (lf 1105927)) (node (lf 62125695639569) (lf 864791188308705334) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726248130400632852) (lf 9150566961834990714964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 5534653800828964536328) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 13422911560) (lf 828755801064947750) (lf 11879456905)) (node (lf 4094124077) (lf 954868679756480570) (lf 4094124077) (lf 4094124077)) (node (lf 16711950553) (lf 16643981418) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 828759097586614280) (lf 3162371) (lf 3162371))) (node (node (lf 6241394715) (lf 16644137080) (lf 909834889216999492) (lf 6241394715)) (node (lf 117111747322053) (lf 8265042170506912530496) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 1130496975025029142) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178801) (lf 8191102043237306908684) (lf 3178801) (lf 3178801))) (node (node (lf 26940786663461) (lf 7527091331768779194412) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 8412670170690432434248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130534359494672422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408225) (lf 8781541973183208931348) (lf 3408225) (lf 3408225)))) (node (node (node (lf 900799099506311300) (lf 918834388870463542) (lf 882796790993436704) (lf 900799099506311300)) (node (lf 1080969475564880016) (lf 8265042165009354391606) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775721031) (lf 131955623329876) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 6124985639985762959368) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220741) (lf 1117009264881107028) (lf 7305766428382346068006) (lf 1220741)) (node (lf 105565935550622) (lf 1080973869248479290) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245001371) (lf 1130496974085505032) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7453367386077380771848) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 126450682773544) (lf 1071978769453793374) (lf 2080595991)) (node (lf 47833655337027) (lf 8265096213702441074752) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307766132933) (lf 1130500273828397082) (lf 130307766132933) (lf 130307766132933)) (node (lf 3350935) (lf 7969885229540465754124) (lf 3350935) (lf 3350935))) (node (node (lf 33538393350187) (lf 7379562415175108132908) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285601103884) (lf 9150611991234194735176) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177901) (lf 1130514568956166192) (lf 16175177901) (lf 16175177901)) (node (lf 3309935) (lf 127553415413782) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1071957876451164182) (lf 1335429)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 16174915785) (lf 9150548943038434689100) (lf 16174915785) (lf 16174915785)) (node (lf 62129856946225) (lf 1130511271360757822) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828891447050372) (lf 119856096297018) (lf 972885277557686304) (lf 918828891447050372)) (node (lf 65424633159703) (lf 8043744286519220420662) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 123159932829786) (lf 1777753) (lf 1777753)) (node (lf 1153058410315055288) (lf 7305604282303086018568) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563860617) (lf 14630469643) (lf 7453376411968333201450) (lf 14563860617)) (node (lf 4765294659) (lf 14227767354) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 1130496974353940492) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 1044916486805815308) (lf 3293463) (lf 3293463))) (node (node (lf 3422855203) (lf 13690830888) (lf 1044957172628963398) (lf 3422855203)) (node (lf 40136939708425) (lf 8412724209487914467392) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394310) (lf 138003205521440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490121) (lf 127553281196052) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 100064886702120) (lf 972862187813208090) (lf 4630585349)) (node (lf 16040583343) (lf 1008900881645305900) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1117004865827848268) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 138004280164422) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1433759) (lf 105562445267008) (lf 104465953177636) (lf 1433759)) (node (lf 136902151184567) (lf 9150593966940080570422) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384981) (lf 136354475212896) (lf 14564384981) (lf 14564384981)) (node (lf 2056413) (lf 891787497707962376) (lf 2056413) (lf 2056413))) (node (node (lf 6107389979) (lf 15435874315) (lf 1044943977012838448) (lf 6107389979)) (node (lf 46734412161093) (lf 126450951569466) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690051105) (lf 1130500273425743892) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227943) (lf 855760899175350284) (lf 3227943) (lf 3227943))) (node (node (lf 30239724216359) (lf 1035953265466703912) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638143177) (lf 131954281152576) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063176) (lf 138004682096676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359063) (lf 972878684514615316) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 864785695783780396) (lf 8191210137324945391642) (lf 581639)) (node (lf 91882494649641645491159056) (lf 100062672142390) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307530437) (lf 1008922871877861460) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 6124949611188743929864) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1026932874287022156) (lf 7305703377987562766374) (lf 1543675923)) (node (lf 499757) (lf 1026926274868150330) (lf 499757) (lf 499757)) (node (lf 52233044189259) (lf 137999850315814) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227907) (lf 7969786148149640167432) (lf 3227907) (lf 3227907))) (node (node (lf 4093911061) (lf 94565113888808) (lf 1071964475802632260) (lf 4093911061)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 1130511268676403222) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 7969759128750899150860) (lf 3309873) (lf 3309873))) (node (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 8412679177889687191624) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584194667) (lf 1130511270018580522) (lf 7584194667) (lf 7584194667)) (node (lf 3514795) (lf 1044953870738587668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 352267) (lf 981884783653765174) (lf 999890383049900064) (lf 352267)) (node (lf 1499315) (lf 109963377180726) (lf 1499315) (lf 1499315)) (node (lf 65427317907527) (lf 119861129461846) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130743) (lf 7969660047360073564168) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 981902375571374166) (lf 7305793449980110340134) (lf 1237015)) (node (lf 1581121) (lf 963882476215304250) (lf 1581121) (lf 1581121)) (node (lf 9224362949183415074970) (lf 1130511267736879112) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 7453376393276635529224) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 475176) (lf 7969885257028256448574) (lf 6375596055)) (node (lf 56630687899719) (lf 8855392024062220468288) (lf 56630687899719) (lf 56630687899719)) (node (lf 129757943210180) (lf 1130512368456482842) (lf 129757943210180) (lf 129757943210180)) (node (lf 3473729) (lf 1044957168736649228) (lf 3473729) (lf 3473729))) (node (node (lf 59926403964941) (lf 8043645201829859950636) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980237) (lf 13422641224) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 1130525564072607792) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 6494001593950499291158) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p36803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x369a97cc05b00fe05c437292f78d5a105420c92f59b9e47cc6e652f380b602b494e8108a5d3037407092e8a5e31ab423a84810a76374a977c8310ecd4bb62c38e3ea5d70334064925519d14ba69308d70a5cf1ab404491f307ca0ffc69452e5819e033467852e382e205dc6b652e183ea345a96fc03b00d94b766e785871c751d663ac80928e0320843805243a486096a96dd2551a394b661489248a5af1ab46b88d810b0e47cc6bf51c78c9e1ae48e38804a5ab34a49558d2ca4af15bc32792570fc14b4e03f805d03464af40f2873d25a320843a4529ba5361cfa967c70b103e1bfa966c0c90402096a965c0830096025a94cc415083238ea374c73b0e861b6437486f30f2a4a62964c6e1258f1c3c05652c5815a1c2c38786d90dc21bcc3c89299a53201c2961c80f0f214b0602e805f1b994afe0cc81f0a57b068c0e352bb9bea4ae62c38323070d495604186ad24a94ade35d865d0ca20acc18d82f4a56b37d4959c32309020e1a955c6ad25554ac69138237255f00bc0f852ad846e07c2955c4910a754aa6356841508324a8e6fb91f31be94a462eb832309d20f72923c085248d4a1e8f98e3c8dbb4a1c939924d1c3a1b746ed8e1d250e1b7411d86bb00fe4a8c18d82f505f20a44156816d031a061494852a79afe47cc6c049c781c21b924bdc9c703c225ea952c06d0006040212ec25d01591d6638088210eb14a8e70e92870dba37b2946c08901811b76939924d0476019435682a505fa073c05b816d031a0614019819907d24a3436e8d931aee054c69146dd80b64a8c95286dd03ea07e468b52a59b3a34ac0a98d80a547347c6ba92a182a63642946c189016e49349468d568dcb1b94056529f901e1c6a948c21f1ab636546bc805b01c2033c0809291253b1c6c94dc80f0e1d1b96372871084bb1c4c12e875f8dd21d7a94cc0070705002610f86ad04b249143ab800900b6017c36c8d571ac21d1c8f981e50bae358a94bc07d00fe35d2945c81f0e2d4a1e943823b00ca197494581ce9a73020c0a8809700a234e294ac05b007a032c949c06d247f02b491f86f2a523356c70b805b083602b236ec22500fe1ab420a85d7146a07943a486dd0e1a02b40678d6d09d23682947c2f905fa0a9418d528d805e498401986ad031a06241f48d591aa6353c6b18d6703ea175c2748a34a50f1974943928b854a0a226dacdb519e60e7c6db528983c225fa943c01f0d7a08ec0419287041e48cc04b5287835207c2942c3ad06d94a0e0ce807f080e0ffc71c8e4900920c8400b5281861a49fe15282f4a4ef0a4417f92768dcb1b9438e8100a4fb086c02e80ad248a1c3c17f86e105ea1cfc14881c4a4f7497439d527982ee040293bc25923de071293ac81f0e7549ce35e8214a4e3207c3c6526f90421c32936c0ad247e1cba935c6ad24d302140a5523da47a054c0418d30a4cf0bf4118831aa4cb1974328806300ca0acc91a5263816609ba930c185244d497e080806d0e2e497640f86f2a4b70b0c17a4e1da4b60b0c70e525b85ea0ae470e525987d60f5a92bc83110094936043924ca4ab0ffc1f2525381120fa2928c6e90e85493e3a180ad0dd21c4a923c6ad248d493611b81eca4970214923524983460712923c0e7029d491612c9243815a49063ab923f903e1c2a91ec15102a63534698923b80a2025a91cc6ad082e104c91bce4123e6392291ac0bb017a0bf2919c0b3246302d417e522f85761a72400c6230ddb1bb4400522d86360be2915c6bd0cb2013c2be5229809e4752913c6ad05ef02140a742f585ee02fc17a522586ae148c2355223897a1a7a0d6c1ab035a1992377c6ef1035488608882b2a43f19bc345521d827e0592901d2030ecd486e13f828aa433063429c52178cfe485615d869ea4031b24900477982221262378c6f10ef1484e18482a324231de43b0c8310ec1483e163828aa41b1474363520b8cfa13243669209858a1a7a404c8090c9d1ee640b87b88f871f0c41887248edb1f2c3ef876ca40f1ed4902c8310f85480e4188810a40316c434d47658b7a1a6a375c6eb0eca0a8a3dfc8310f7d47fe1368265018147f634591fb8a8a47e640a88170fb147de33584a3087211528fac01d00620daa8f9c08906620fa28f8c6cb0d4547be39d881f0ead47b63c991eb8fea1c728f4c3930b1f163c2ca86648fcb1ae43f288171051479e0338390a3cb1b3435151e38cf61a828f0c061078601da8efc5fd0d8d47762e485c30cf61a7c35d8664893708cc30c43e181120f8224ac49b0caa12528edc5510a9a1b1a8eccd0309d2341a8e8c089065647428ebc067075a0ca41c951d580c203641de8076a3a701841da8392a3a30fe41f051cf876a0e428e6c3b50869472e35c8307104a209c3bd51c989da1ae43e191c79062208a8e2c23903d9470e333868d0ade470640987e3904e1f8a8dfc205237b1ae43a98803105546ee2fe91b98a421b1a643c6a90a120f442784c618d960b040a4c4d70d3d03b6076814898a3314463084a5190d314625484af18a11a3e33386730d1d46de16e82d915c946d616e82df140d111e2228447006918163018605015946ce2f5824f0c4d46c6355827d05c60b5416751af8a0a1aa4293843f09d946b68d684a909562d5a8d6cb5509662e1a550d1ad14e612cc55051ad895212ac53b468b8cce1a2a8d5c37f0749) (ReplayFast.packedGroup 6 0x197432881bb056a04dc91d80590d760c646ac81db060a21c49c7477580d21dd498880cb25ca364a988c77526224e760ed81d91b594c46989816d2622089c92f539b817e02dc92481c527334afc6c8525f80b24a943e88743038a0044002925ea54b016437d871f25494e4e20d92388eeb1dd49899247030a197432881bb056a25ba94dd29b03954c46989818500b24c446cb80cb00da1be43fa9392a7171ab455b477583b202fc0598775271609da9cbcd9d23e6366a9c9c71d26c54e2e31d8dbc8eeb07649ad9313030e05b405f80b700b20bfc9c58227272636a46dd936d03e2345c0cc807b0ee94e5631d8272a727089c98981372476061c0b680bf00b24dec3fa877305dd4d8e0b680b700b21ab49b1538b830a36ca9b1d36302014c4e0c2938b05324c4c0ec8db2a72318ec13b538b826e48ec0c2924700b21aec6a88d5d0196089c9c5831926fa076c18288c5271f491c6a881851aba0c140c38d67270605b492281f3262e355c0f08ae8a71b4ce46b5538ba48e061c6b39383030a35741138d51019605b402c80bf270e02b4385881f0de64c54699803b00da4e260ec8d52a70f01fc03d8d57270b4db468753838d5a104c20b8d6323e63582989c185017e02dc02c86ad05324c446cb80cb00da1bcc40f870b0e2e4c4c1108ddd270307c49bfc02f02994c4e0c28d970196061c714816d00b21ab49898d4301be040c2408e2123e6388c040841301594c4e05b9312a6fb37c414c8d58a6f708840d1807f0e221d0405681cd0b02182c30d92391ca14c661189318a6f34c7c571477585de1dc43ba880f0fa21cfc38981cd015a160420d92390466186a9bad3751b114dde1f48db8a6eb0b346f5537387d237da3c5c80f0f154dc61168dc08f2f1ddc3cb536f842e034c9b68dc1044608946e48dd7061a18ac13b536d8106082c0f6536ba5ee375c11993698c56185a967d2cf01594d9e38680aca6cb032c6c7536381ba05329b0cdd9059a37c29afc0870e9d4d763be830aa6b7032c6c55359a4ba1c0a9abc0e102014d56282843f0a4e13ba9a9c18504620be29a8c22f0181052e04286ad045e09bc059814aa69f0b6c124830aa69b08b40f8523b8ece4d2403482b9248e1974328812b24760ac23b4c8270ed14d2e356853aa6931d9c15c8d788efb20543be474f835208d40f846e78e9e005c3e886e6a68f08bc0e753458d1a4d0e35c8813104e20923b3c7670cba0a329a0c01d02991d9e3568767261f021498747678ece4c7c99282c31af14cfe35d8123062d4cf635d933b82320c5a99cc62f0c2d1bbe37787bca66f0c3417a47678ece2d22986c65d26194cce0048dc4a6570b0c14447c5904e1f12670c3b308611d9e3b38bbb058619749958e088ecf1a9417f82d505ea33847048acb04fa0b443b3883110224ccc1638cd6a66b095418353338ce61a3240ac81710294cc638980aca65f35ec9238d5ca65b491c6bc47b7904e1eda995c28b247635e2994c3e91c454c9e0f88ddca63f0bfc98f8b48a64b4c7c571532380ba49240e292bf1ae94c861868d78a63f2b2c1718bba8de30c1c3788766a63b4b9c711531b9c4610547165317810a4c5a98cc18505f94c5e0f781ed005e02fc91352478306491a98ac08526271ab49875311810a1ab401d8d43261f03940a6522d847e18a430b4963a45a258a986d23b05154c2e6ba85d71b0148b6121922d0dba496c6e381d71b5d48b692d82430d7608fc985922ca3b34764677530b847e496c92682430d7605b40c28189031a186c94b831b256e167417a82911416383c70b8963082e091c1298d5b1af2120407092f2a613086410d8dc0a5eb105c20992f4a4c30344965523b81ca498269ac0b3016e48ea686d3091a6a34340a88d109a6b05740a98d34a61334dc6b681591a294c1e0678d14a60b36740b88d62a6074c0c17e52e3a5c6353c0b78d50a5c305b46c8816f02e235d49238d56a4df02b493787488e8f207c3a3525b8572496a36cc6d925c2347a981c2b705f14c06973803900d94bfe3568de323e6378293ec1a324fa4a244e552fd810e08dc0f681f103e6066493e52f98346161c0e652e9901e1cfa6a4c1d703b633ca36cc20103f236a2153c189054e0bd417e82ff046e1b6408e92e48db3491c94b86d91b22491c6ba811d0232048467b8d3d1a920f1496fc73324bb203c37b46d9a48e1b6408e811919de4b7c69a925d07891b6608e811902424b7c36c86f30e5e352467883c51a6d3526356819702a214f46a485370a82352a96fc05d043e1c2c39d80ad082a106495881db257a182c4e552b18d5a340c8f98d00878b01740ed92de80131b740048189248e35c46c7811902a234ea004c6dd0dc20f146aa800902e2363a370c07900fa01fc6b88dc1030a4ac21e2c0cf1b1d002600486dd1aaa016c70e92f7043e02b4385870f0db21b84397871b078a37046c792e900b61ab40808103052211d417a82ff032e14f42998dd30902149c6e68caf23e64a562eb8dce878b4ba402d8087046e07b40f89273003e00946d381dd19ea37540688077078a0ee46e88dcd08f6040a004c6dd1aaa387497b821f00123704043823703da07c4939801f004a00bc6c792611b4e05c46b8807d252a33d4068807707863752004c6dd1aaa4ba470e92f7043e01fc0ef8d8f019e05c497c829105ea0bfc00492fb83ea)) (q (ReplayFast.packedGroup 6 0x76c0df8d771c0201f405692a9245a380a6d3c16d0196065c35d81c905220bd469d831b031a06ec6d381db1aee37fc0a885411a7e049c6fe4da782da032c0cb8daf031a06ec02c8d6f01c2040c6d38dba9b5f34ec06581bb02da02fc05b805903b22acc37986f7103e203c38b87330eb6065c6d78d77043609640f981f503da35d26d7c18d02da03840a881530206369c6ff8d2d1a96086c12c81f31a69369e3568527136d34ee0e48291031a032c0dd816d0176016499b8d791c2e01f40708daf007a066c55986f3103e1b5c38b801702060c7423a848108f2383c70a83b1072107260dd81c902da4c44065805926ae1c5c40f8dbd0de62acc6d6830d1b5d2ace02c81d9007a01b2558c0cb037605b402c8da7156235ec9ab8717103e4ee4379936b00dd2ac60b68da71a764c4495280cb017e02dc02c822724be076455881ed15664d5c38d880f0ee20bac1668da8956706ec05f80b31aee4e546c34ab19a7605b46d380cb044e497c0ec80ff0cba194415a92a5037635bc0b680cb044e497c0ec80bf00b21ab435d807d26ae1c7438d87f5101e36f43888771063209a405682eb0c2e04fc6df8ab10c062aca69dcda703764a94065816d017e01646b88dc926ae4eec38d8d1d02a2203c69d87711a6a4ef46e0822327570b341754da783764a94065816d017e01649d58d711b9201f40708dc7277634740a88d3b1a6a07cc9de8dc104460b346d38127007a06746e881e30e961d2440788210dee1c6c398806f0206129c0cb53bd83e601649b68dc51b4e08740ee803d04b201b492e875aa77706ec0a98d70a6d700f46d952a585fe4a9414882f526d64eae14c9327277206ec6bd80e100fa032c05b80590d5a4eec03786f3103e1b5c00b831d07d24eac71153bb816602dc01b8039007e34949b78e1ea75706ec6bd807d0196016403786f3103e1b5c00b83212756387a993c0bf016e06640d19326a77303fc0dd818f0d5a4ee470f839f0746388471284890a9e14ca9dcc1bb1af64eae05980b702a2054c6a18d2500a24dbe2038098a6d70bfc952829105ea37241718dc7037635c405980b702a2054c0ca8d3b1a3a2ce4028812701323744203841d1b960e8c57d52a585fe032c07f81bb02da01646de8d7100fa4d5c38b871d103e1fd43798711254a02b46d3803d00da07746ea8dc51b8e4dbc95fc1531a394a9605f86ad0cba196432892f725ea375c6e9861b031a0ad46e4938b060a4c7c1e98dc51b9e4dac8f985a49b7b06ec6de81c99ade032c0dd816d017e01640ec819b24be4a9411487d11b121d0c0e44dbd82da4c4495f80cb00b24d5c38b881f0de636f46918dad0072076403653118196076c10d925e9b7b01640b693570e3a1fd43a08717103e1bcc95f80cb017e4c446de925f00da08a4002803d1b7e07260e4937b8b02186a6dec0cb016602fc02c81d904ee4eac9bd82291b7e18ac6de53ab817e02dc0cc81f126ff054c68f537b8e2201f40b680ad0e8202fc35681cd0b02186c6df860b26cb32bc09f8b48a62301640b693570e3a1fd43a687410e2201f406580b3017e068c11080ad039a1604137861b03e607940f1937b0c160b340c68e2ca57f032c0b680b3017e016495f807d26ae1c5c38e881f0fea1bcc38887410e9a4c440ed81d91b5a4db4137827703e636a46de81a3044218ac0f280ad039a182c6df5311819605b405f805924be01b410d82210452001401e8dad03924db42c0861b1bd54afe06581bb02da02fc95f925f043608846bb936d1ae94afe0dd81d91add06ee05f80b70d5a061c0dd92bf26ca374a95fc0bf26be4afc9bf93a326214dfe03f807b0102347c9b1d2551bc54c469af818502da01649d58ddd1b22032c9b1931101594d8e9af80bf045608746f593391bb14c46988937f26c54eae9d592bf26fe4c440c2816d017e02ec05b80590d5a0534017803101ba0fa4080871d0fea1c443c980ad044608940e88e231c5a16042ce92b31c414eae03480cb25ca03149d58d92a76f088c10c8df0a75704dc91d80bf0196345492a93ab1b394afe9af937f2622061c0c2816d00b238a46d08de7019601fc11192bf015a4d8e387880f0e364d8a95fc187016e1ab49da92bf1c894ed605f8411082a38f472893b18b3a186a9bfd37f030e0a440dd8dd326be379c09b923b017e02ec05b86ad039e393c019877507d239442eb8e44a6ff06ec05f80b70d5a4dfc9b2d365270237029b2c1bb25ea4c440c28dc926ca04dc91d816d017e016403f8223015a1c3c40787912762373c2eb8dd70c3616049598dcd0b2237529d9c62f1b894ec60dd92f5262202dc02c86ad23e60fa46e6831d065612041c0839f1b954bd635692f4a747106c20b92392746186a9d7c7751c554eb61158deaa757175c9d4d3391b494e9e182825e9b6b02dc02c80690d5a36e48f983e91b6e0c7419584811b6a0e029d2d35f1b514dfe14880bf017602dc356937f039d4e8e2ce87751c7d4e860ee8dbca73f0e7c1c1538f8b0207429c3c7751ad14c4e17f8276a623491c0dd8d5526be355c09b923b016e1ab46b487751ad6175c6b192bf87d200c40a64775817e164c30d41bb830e0614923816d017e016498987751aa235746b380cb044e4e0c0dd9387015a1c3c407873f271221c605f80b72492071495f8d568377491c0c287751aba089c6a880cb2626) (ReplayFast.packedGroup 6 0x2b42eb91f307d21c3c96b8d7f063a0cac4078d7d0f224e7a29fc1bb02da02fc05d80b700b207c49b68033033234446b7807b007207640568da70e1616042c3881f1afe11fe3798dae88fb106c927816d00b201f4056870b103e1bcc23e8d8f1566362a23ec41b249e05b402c807d015a1c3c407879106064da438887f50f9e1c2c40f86f3017e11f423f853f09d2378c9b681531a5514fe927816d016602ec32c86510a5a14a423a853d0a8214fc6f08de507624e161cb84350c76168229fc0bf26da054c5598d1688ff37049b692be88fb106c927816d00b201f4056870f101e1e4418193690e221fd43e7870d10421e8c30381890d5a196432886a506ea16a49c28cdf1b92373c274832307ba2cc42968529195215742e582cb059211fc23e853f238d4e1620d816d00b201f4056870f101e1cfc05f80b70b0e4e0c0f8936d0332071c0ec81531a2d4e0e3568de309d232a29b4c0bf016e016435683c907d200cc18e832b03e2377c6e08d5f25fd0c0e20d924f02da016403e80ad0e221fd43b9870f101e1e443038189016e1ab418191f307d20c74195925526d24afc9c181531a514e0e02c858707060e7c0a98d26a6d301646c78d9b1b32357e2c3939e860705b435688710606357c71143038d5a1a9416682ed16620bc45a4830309d2139c27085d50b9a373c671932385360a4c8e348718d5a21c46cb53018bae2caa927c607031218140dd80bf0d5a032c06680c51ada365c6d08da51b2634549b692551b2221c66ce82cd0bae13a459546078c0a00240dd816d017e02dc02c8d4f1aaa359c03e8607270621c46ab81f10066354c0ec924f1ad608a49808da7019a03149c28d58a60302ec328865b0b02161c6b08d6907320e4c1db8496a49f00240dd8d4f0c0a359c05f8d551aa607649c1860700fa05b402c861b0c2e16049918da704364c026d3d24f038d21c600486051ace4e0c6aa86070376353c03e816d017e016411088711ad6186c30b85811b4e071c3a187d10e2602b4991c0cd260318bc6ac4da783b635643058d6890e300246aa82210c0a359c9c181bb1a9e1ab44388d631abf13a469dc5d7195d21c60dd8d4f00fa05b405b80590d5a47cc1f48d61063a0cac2c38d5f073e0e0c3c8880f0e1e02b40658d508c0b00240c58d5527121812305c0bf26d11816004818b1aaa06346ae8d510cba194415a80bf0c0a0c1498f81c91ab24e3430381bb1a9e01f411380cb02da016430587430fa21c4c37d80ad07a610649808d628c17089c0e282e312fd1816004818b1aaa181c0dd8d4f00fa06346ae82271aa2032c32e8651056a05b405f80590d5a18140e385810c16186c6ac8d6b0b0e35848f98d63082a02b438688210e9221c46ab82cd0bae07a2305c6070376353c03e8d51019635740b680590d76090c18c932523de35ac30593728c0f02fc05b8199034607c46ab460580b200240c5818d1aba06ec6a78d551aa2032c303807d044e197432882b502da02fc35d87430e761f4440f87130eae34ec9be831904be4c9430e86050c2e35aa69dc18b001206ec6a78d55031a3574113816d0e7e203c3b888711aae2ac616682ec90e306ec0c58d4f1aa202fc9b681531a1d181e03e822702da02fc05b86ad10e21d0c39d873f0fa2207c40787130eae1dc405682eb059a355c0f881ed006607cc1f482591ac6356420a938c8013197432880ff0012181c69d8da705c20a6415a8ab126460a6411380bf016e016453182cd273207140cc819b03e236a29ccc16d27314e6e356841508324e5a991c227037605b405f80b726464e6639f880f0ee20bba9cac2cd14c5369e0048da71b2d4e2e2eb8ddca6e708a402c80cd015a1c2c387881f101e1d5c39f825f038e18045dd52a59bba07d46d951ef843602fc30d86170b0218740e391ef04bd369e05f80091b7a368469d8607037635b45588da7254a086c11082291b2636446d2924d04d2185a952c1bb1ada01f40b680bf016e01646ca830d1b2603349528da50c36185c2c0861d04be1d6c407873f038e4af49cc536b83e23642952cd9308364bf493e8d909a7700240dd8d3b1ad936f60c68d969a77181c0048ab1001234ec17f8da71b2d36be1c9839b00e1201e41388070c9d369e3038009017e0bd41488da7043608a49d48d929b4f01640b6939b0e861f4438f93569a77181c00481bb1ada0a64113816d00b24d5c38e87f50e824e6c558c1d91b151d760f981e28dc3203c38d93568c0f00246c741c98d5a4e2c1718b30837b1ab45ce4009a54a2ac40de800903920a4499b8dc6839300249528ab1037a06346e992f50dc206ec6b880cb02da02fc02c93570e3a054c3fa8d1d0e224db40568dc1044a4ce46eb400995624a940de80ff1b8a4adc00481bfa45a37520dec18d019606ec0b680b700b21ab40e48d3b1b5e369c3998735101e1fd436f86f70e361cfc388875d0c0e01b40ed81bf037a35dc6ff807d01c202b400b8413063a4dca303c0cb02da016400080030072040c30381db037e37fc056848108264b9c6fb46079b5a00e40028001006e032c02c86069b4f34ec0e480cb00b2369c38b871d103e1fd437987570e221d046de806d006e00040028039007e4dac303c16d016602fc05b821b04b2097c05681c703e6187430380970c2e34c29b5c0b3016e348c9b78df29b7b032c0dd816d00b2))) (q (q (ReplayFast.packedGroup 6 0x1af46c9815102a634fc691820f1a690bbe02c92c4853b0a74004877505de368a4e3c2cd15d10a760dd800905de1b749af8d971b2235b416682ef00124d7c35e8d8b041e07d44fa4295853a0a548e3497b86a615f2302d1f31c89180e004935f1bba06ec94b80b700b21ab401e819d002e079418e83038bae4ca2177c00926be02fc05b86ad0d761af418186170dba0c64920897b1a2e0bbc18282551c5a37747048e2b0c0600cc1f4820f1c46175c4af4603801206ec6bd935f252e05b405f80bb00b207440e7859705220aa47108d5d0832271a177c303001202fc30b86dd0d760c644bd8d1726be49040dd86bd0c0a0bbc6c48deb041e2ac2177c1bb00124d7c94b816d017e02ec05b80590d5a180c92281dd05de073c9d293250066175c9bb42ef837600249af929702da016430180ad0e221fd43b9829105dd18160dd800926be4a5c0b680591c5a180c30292448c07180c5dd4d17849a093c4c6497b8d76002405f83030c2e1b7418c8d17177e4d7c182824912f6377268bc00926be02fc18186170dba490435d831903762efc1828d39060a38b468b841508324c7268bc305037600249af929702da0164921860583ba36ca181c00926be1aec35e83030dba0c64920820f0c091d6e94c8e4108223922305ce2903163572302c61d037600249af860b0c0a1d6c0fc8d171a73054c6bd4d17860a282a3adc1bb00124d7c0a98d748c17016401e81dd00da1bdc407875b04b64e9c0fa8ddc8c0b06ec0598d6f1a72345a2cec70b01590c0e00487752742181430581f900121dd405f861b0b3a18740dd935f252e05b402c8e3f060634bc20892551c8d493e92a8e228c1700243ba860a8c0b00243ba935f1bd21af4004935f24fe084492a80bf0c361674302861d03764a5c0b6805904324e1c0c6924f254a0c146bf8d81082209729c3c009017e186c2ce877503764d7c94b816d00b24e8471e8e450822490a952c2190d761af4004877526be49fc10892550c3a06ec94b816d00b21ab418c924f060a0b3412e8adb15c60f4c723527f80121dd49af81bb0d76258c18c924f1b0e2ac46f4524fa75e0022558c305059a278a302c009017e4e8c30e81bb00124d7c94b816d00b2181436e9241015a1c443fa8773249e07746d983051ade2ac46d4524fa6be1cda302c1bb00124d7c94b816d00b21dd49d086050e6e49069db821d1bb91cde05692430e16207c3ab93a7254918160048775274206ec9af929702da0164302927f05fe1cdc10c924101591cde004860ba6be37a2302c00903124d7c35d831b05ea0a4430282191bb518160dd800926be4a5c0b68059015a1c3c407871b270e4d5c6bc4303a6be37a410c80ad0e16207c3ab93a704be38ac17f927f1c35002605f83030c2e00243148dd4801302fc1818605016e016400487371b42032c30586071bfe0c148f78199034607c46f347378e6e02fc181861b0b0206ec0b680b700b21ab4305924f1ada032c953936903e200cc0cc83e91b4e02046c05369a52e35d40d18da6a54f1ab42098417254d493e3058737017e0c0c30d85810c2e05b402c86ad00fa493c9b4936b1b4e104c20b9396a6d703343178d92a6d302fc05b819903464daa927c0cb00fa182c0048737017e0c0c30b861d02da01643039369249e02b41829241a482097a9b4c0bf0c3602dc2098417250e0c148f78199034607c497f52879c0216446fa460b817e0c0c30b81db0c15493e05f83030c2e182e30386291c01181e05f933880131cdc05f83030c36160430381890c0a00240b68059265e365c9938e2900fa032c91c8da703b637c43058e2aa4731ab420984171c4647cc7104737817e0c0c30b860703121cdc113821b0c5e37c239bc0bf0606185c30381891b9208749d943038c0e0624181853f8a7e08a41158dc88a7f375c1138e2c8607493c30381890c0a06ec0b680bf016e01641818dd71b1236947168e51247201f4056870b103e1cdc29f8deb03e207b40cc81f31b7e076401e81b88a7f06ec6c4807d02da016491c80ad0e1a20843a480b3059a068c0f181f3247911f692a8d308607493c30381890c0a06ec35683031ba638a46c2847d1bce0b3429f8415083236b69438e448a7f11f46f381a30376361403e816d016e016435680ad0e1a1c3c410880f0e921e440f485d71c8a47cc1f48e3d063a0cac2c3939f1c6911f60dd8d8500fa05b405f80bb016e016435681f1006606641f48dbb1c8a076401e84151b4e02b42c085870e1638f440f847e8607493c303818902da016435686bb083611f418c83030a7e01f4056870f101e1e449b48dad1b1e37246e7938d1b894dce1828b9c9b5b36b49ce93729b5b1aec0c48319017e02dc356819903364c9c0f88dad1b22378c9c6c305271313a45ce5373883605b402c807d015a1c443fa87cf0e1e203c39f86bb03120c646d381c50b0e0a449c6938926e6367427481c8a71b160420d816d017e02ec05b8e231c42377427481f100660e6423a852ca7134dcc1828daf03914dce03e841b0d5a2e749b98daf89d237da29fc6bb0c0e062418c841b037605b405f80b71ae235ec6b68d771aea076c18281f1118a06649b943038d76181c0c4847d0632106c0dd816d00fe0c0c6b88d7b1ada35dc0d181db060a4dca23ec41b249e06ec0b680b700b21ab423e923b1ae214fc94b8d752616) (ReplayFast.packedGroup 6 0x6ec9af929702da0164056933d2502062470e81bb00124d7c94b816d00b202b438688210f461b7c35693a1275247cc1c8801301c20f746b14391a7524e8435691f3037600249af929702da0164056870f101e1c6c38688210f461c2c40f86f30dbe356c693847507220f7470843918176016418e800707220e6c03753a9836a383a9d0c00926be376a99ec7110fea1f3c38688210f461d243919297031e05b405980b70d5a36f491e93131c42365c8f9815102a6388c6a18d250bae01441ed83eb01314c4e3569283859a2cc291ecda51c5a48f416681f3028a00440f14dbd8d5a36449898de70a52065499e8b9c8e2b1c540564da9859a345a6a0cd6709d2358a69ace5109d248da673cd6b082a358a37bc6f70446089471093b11c591bde9af8ddd1bc24ec49cb46df9a82062c67386070dbe4e6c6d246df80124d7c0da8d45015604f409f81bb252e05b405980bb00b205440a98da9082a4b9c6b18d471a5638ec69a8db903e600f40ce81e30e96203c36f86f70e36005c0378d27063a36d61cd8475072136a60a980ab027a04fc91b923d1a620f4c1e581f3160e079c6df92830e96203c36f4d45a5fe10546f54ce79a820634004935f0c0e339c694d3972751339e6a0818b0c0e04fc0da81bb00124d7c94b816d016602dc02c86ad015a1c2c386870f103e208440786f30e5e1c8c3a487a30e36352c3ae91f319ce36946de8d9d0eea175c1ec81e707d602440f9809d1a29339e09e850b027e062c0c681b5037600249af929702da016435686a502aa05440a98d291a4e4d5c23a843f052214cc29e819719ce35142e685d50bae388c67182949a8b06ec004935f252e01640f4931f000a4ee40374ce785221a946738e2d246e4c7c2ec85d1052934a66d48d328ebb366c0a881531a8a34a469a875d1b6d352e0dd800926be4a5c0b68059015a1c3c407871b036a02fc05d8de11aae4d5c14881d50b2e37a26a0c1bb00124d7c94b829d036a4dfc0b68059252235040c793a11c3a0894056870d10421d24356813f1b6a352c71e4db5827e06ec004935f252e0a740da937f02da01649488d41031e4e8470e8225015a1c3c40787910e1a20843a486ad09d24eb48f98d9d1ac605440a98d471a5634d40f98db4a75b13a46cd8e3b274b054c97353a1853a00240dd818f250206d405f93b11c1d3506004829d036a35049bfc0bf0d5a4ce49c98e3d276a18126a0c00926be06d4948818926ee088c16681bb252e05b402c86ad015a1c3438888210fea1d243b986071a8238f47288d4b9b4247cc0a881531c8a352c69685d71a6a07cc0f34d41a6ee088c16686ad09d248dc1768d411b3647cc4384d418d7e1aec0a881951672155c090811b1a8148de3569236a6ef1ab47108e2923e613a47115291a5fe13a46f341b5837600249af929702da01643039377036a36246ba937f044a02b2301c5d71c4506d635693a5166206d49bb8607027a180c0c6929127414ea66ee82251c594a46004935f037605b405b80590d5a063c70e82251aae379c24084e91a4e378c38e83e90fea0c74195879307020e7c6ef41b5836a4ddc30381bb00124d7c94b816d00b203fc0c4860b1bba38b411280ad0e1a20843d193a92522388a9d4c1bb00124d7c94b937702da01640da86071c5a377411280ad017e02ec05b86ad07d24e3c1958e1ea74b04fc09d8603031a181c3018e1d03120dd4004935f0d5a194432d849d274208949d1cd571bce120463f53a18c06062414e800925024ddc0dd935f252e05b402c80ad0e1e203c38d8d5b1a4e120470b4603836a4ddc30381bb00124d7c94b816d00b237747168d97044a05440a980ad1a8634943868d35104236cc0f986db0e92180a6dac1bb00124d7c94b81e303ce06746df8dbb0bae36d29bfd3770c0e00240dd80bf017602dc356939f07d24e3c1958d7ca6df0fac1f253139b22054469e4da99aae343c6a98d350ebb06743ae4d2780b2040a0dac1bb00124d7c94b937702da01643039397015a349c9cf93131bc636449bf83230e1a20843d186db0e16207c3c386f326ee06ec004935f252e02cc05b805902a234f46d48051007a4dbc04c8ddf07d60e7c1eb834900e204f40da8016a627181c693939f037600249af929726ee05b402c9397015a1c344108749059a4c4c0f181f327414c4e3038d27273e0b340dd800926be4a5c9bb816d00b24e5c05687110fea1dcc1ba829d016602fc05d819926be4e5c32c865103a2073c2cf82910c764c4c17553a18c0e349c9cf82cd037600249af929726ee05b402c9397015a1c443fa877306ea0a7405980bf017619643288273274218ec2cf53a183aa09bc14882ff05d54e7e004935f03764e7691d9399a61636221eec5d707b94dbe05980b726dd4dfe004935f1b2206ec9bf8d74a72f088c9d64d27a6ee181c0dd800926be4a5c0b680bf017602dc02c86ad07ca0fa41fc92551a4e37ac6ef822b271e02b2693d377037600249af929702da02fc05d8059044602b49c78d7d1a4e054c6cc538f8e1e203c3c8831d006601641cf938f07054e366be803f073e01ba9c3c291039d4dde3038375037610643ad8d89263b4954962cd3102a63692303c60705394a9623a929981c2040a93fcdbd1b4134e69408e169a2f175c5a4477584460b340098015028a0f540f4429d83760a746bb800926be)) (q (ReplayFast.packedGroup 6 0x5ec03e80590d5a070c10b83e507d20fac1958e4f26be08bc6ef8dd9007e033430380ad01161c2c40f86ff0db2024a727c1430386085c1f3822d1c9e4c8e92a93c09c9f06d432886ad028647cc32c85a901120fa419583e5272605ec03e813700b2196c056870b103e1bcc71b9255027e2d245a18601169a108c59c852716521274249811b1a1938de02c8dd71c82380c71c81db007e0e7c03843e7836a0f9c6f541c3828602240da939302f601f402c86ad1c62070c032935f25224e5c05691d11bbe4e3c1f44e318112002406180c50c0e07c401280c0838706d4170853f0d5a050c044939302f601f402c80ad0e16207c37f81c307ce17560f8803307d1139e01c809287cf06d432886ad028647cc32c85a9252237042c3813f1685070e044807d0d5a37ac0f681f103e600cc1f38dbf07d60ffc01e80931a61050e27481b5272605ec03e8e370286378c0e18e23047608c49d693c2838713a40a18de31c6e085c0da939302f601f402c82cd09ce08bc6fb80cd015a1c443fa87730385139e0da84e91c92050c6f18e37042e4e4c0bd807d00b213849d680ac89c313a46e781a3059a2d242ea85cd19c61384273817b00fa1a94386871110421fd43a4877303c60bc417682db2645050e71b8217036a13a49c9817b00fa016411b822d1c4637dc06680ad0e221fd43b9814303870bb41828d9c828706d49c9807d02f638dc10b805909d208b46fb80cd015a1c3441086db0e16207c37980b90e9e373c0ed8e49046e388c05e8ce309c2139c352814305960b240d3858125ba475c7238e31076600fc1cb839300e211d418e83a3002e390c0e1848f25e635020d3c0ad0e261f443fb870f101e1cfc6d381cb0c22069c14d861f238d38de0da84e91c921384273939302f601f40048059278a378c11288ab1c460bf414893ad015a1c3438787111042203c3fa87490e361cfc3b98e371c9d4eb60658d9c9157378c16688af1156030406d93aca743392432c865127414f160da84e91c924e4c0bd807d08fe03340628df726da34aa9e1cdcf1bee4ebe0ed927ca74316a496e8b429c9f08940048dcf2742388c17e82f90522393a9d0cdcf03460894671817b00fa1a9416681e303d20bb417885e505b61754991447f80b2021c3a781f11b9e00940198199045236e405681d9007a1c2c6d3881f0b0211fc96e4e4f80b249240ed8e11061a37da0dac07d00120164356813f036a393c04491f326c60fa471e8de7065638d401f839f24aa34b4062937f042e08cc11e8dff1ba607e40d181db03c601c492e874aa6ff022435683e9004e4dfc30b4e4f836a04fc03e8e452742085c119823d047e08e46ff8dd31c52379c06681a303b605e472783d31691393e02c8da70b02393c30953a1836a185c727c6291c9d4d5e1868e169c6f0ab49ab8d40836b01f4356817b09d24e8405c8217046608f411f8239036a37749bb8e231be20f941fc83e9019a0c749648e2b0ee316043148612836b4e8411c823d0466085c05c84e902f604fc03e86ad275e47cc1f2925507f20fa418e81b527821dc4314841f15f638fc1cf8e368ee301643098581259237346fa81db0ee14b2602c841725924efa9e0c0cd018a348a9dfc0590f221cfc1c1839f1b9637cc0d181db038d06d6274817b00fa01643038dd925fe37046ef80c50072105c0ed81b4a75f08e411e8233042e01646f18df71b9e076c9d787718346184c2c081c70e7e203c5a6874b0ee2078c12782ec836b0e7c0da80aca77b0e7c17753bb83b6369a9dcc6ad01120fa4013937ea767185c9d7c6291c8d4dae04381f1004a4daa9d6cdf71bc60b8435d86bd01aa367418c93a99a5608449d2c1f915614dfe356808926fe0f929b5c6bd010e07b49b580c0a74300243568617274202241f283e9084e4e8e01380c0a743185c31484e91c8d4e7e32c8651047e48b417e861b055a16929bfc42701814dae06a8214a6c7021c11c81f100661ab41f4535b8cb21944043874f047206ee30b861b0c5216920dac70f24ba01c2004c0bf037606d406680c5001235dc688925526724e7a927c475020548f631d8e2a9b5f185c9d8862f1be931ee31d8e4690e339442408d6a8c07196c3288375093a1ab47148d5d1c5a349424092550c0631ea3aec65b0ca20dd424e86ad27451b9e92a8d2c8dbf38a469284e9249d181e6f38d1f09d24d8a1c8c62f1a4637fc92a8dae853b18bc6ec4009836a033406580091b260a749408d94853b06d406580c51a2a49546ce800926be364414e8da50bae1ab46cb8391059a0c845958d99079e101c5834391836a032c0628d1524aa3674004935f1b220a746d285d7014a06ec94b8d9710e20b346d0818b1aa203849ad8059007a067437381e8853b06d406580bf26d6185a0dac009037602fc35681b5053a35fc8f993b1273d0a76303829d031a1b7c0da86ad07221d746ad91f325064c6a6adcd9b274a1d6a3aec3910c0e02fc00481b5053a063437b818b0dbe06ec9af929702da02cc02c86ad015a1c2c386881f10421bcc39187490f4648f43ae91f31ab603840a282cd1b2e388c9dc83dd267b001c0374d5b9aba358c6a5c77507b91d7671082cd0eb90e4630380bf001206d414e818d0dee062c9af8d451a950a76004935f0722181c05f81b50dee3874112829d2502376a1c8c60700120a740da937f0dbe) (q (ReplayFast.packedGroup 6 0x96412d8301263e18046d381cb034a0a6466d81a69abf1c3c407873f0e16207c3798059006606640e381c50b020a641c98d530736357a9bdc05926fa041c6ac53778e16207c3798db7956636da9b7c22b04b20c146cd536d80124daa6ddc22b00fa05e402c80ad0e1e203c39f870b103e1bcc1ba8dbb1b9e4b746fb81db038e00140364dbb80fa0164056870f101e1e4400486ad064636ec29d853708ea0e041d093578a9e37426ddc32300b202b4387880f0f2200243568dbaa647021c00492db845a07c40128e3581b60302718c22b00fa05e402c80ad0e1e203c3c880090d5a378c6e08e311bc24aac36f8d569c63002402c86ad064636ee2c3838708ea14ea69cc143053a0b84004865d0ca237ac72480870e9e375c69c875b07a64aac15a8d6b053204fc52f4d399bd6021c3a782e10a7e05e403e805905de02b236fc53b01c20a641e7c47525e50bbe385881f0de637ac043874f1bae2acc6df429d82f201f402c83cf26be08f49d886171bc21b7c1778791101e1c3c056821d05390f3e00481790386187c1e786df255610846e08dd91aae33960ed86e78532497a36fc20326b63782101c3750822080a30fc21d044e37121e7c009038605e403e8059015a1c3c40787910e7e0bbc2c18de1079e161611c937a8b071ab429d847502f201f495584211b8206d46ab442184724daa1e7c0591b9a37846fa8087047207c40ed8199038d0bbe35680090a7611d429b805905960c8c1c383810b020e8430d823905db153c6f242cb86ea080e9ad8de2838708cc99c41b581c20a6497941438d5a06d40a181c323e638f4165842105de38a41018e51079e089420c807d00b2068c17685870b0a369a177c42100fa05e41774421818a1b9a177ce51044a1ab48f98e3d0832022402c80ad0e16207c37f82ef1bfe49549648d2c85df1ab48f985831ca238f420c822500b202b4385881f0de61c3c407879125b6394471e841900b2374c2c3933d07050b2e0da81431ca21ab40e191f31c7a1064044807d1bce1d3c6e982290b0e10841658e2902f20bba210c1431bce070c0668e31045a37fa177c0890e9e374c2c186ad23e638f421082ef0b0b076c6ff45838d5a47cc71e839f23a238d2210c009045a4e3a0e1c1430386032c6d043e78b0e2cfa178c22d26d9070e0da81431ca2391420a81c31c520b2c6f385d705e20f3e6e98d390db90bc60a182ed1bfe076c4e542ed801208c49ab82f8859701f40048059010e1d3c11b8dd303e20bf41148199052236ec0ec81c50e861f4438980ad040705bc6d041c3836a050c72881c326be36a46f341c3836a050c728841500fa05e402c822b015a1c3441087491ba6070c6f385d7059a068c0f441c38286374c0da8e51082a01f40bc8059045602b438887f50ee6138c2758ce50d4a070c6ff81db0406187c16582f105da2d2414d82930602174c8e342cb8c3e01f40bc822b05960b240d385850b06471a101c087045602b4387880f0e7e1c2c40f875719ca1a9412f9243060207cc0f781991b4e07146dd85850b060a4c10191c68387021c38688210db61c2c40f86ff028601f402c822d26da07b40f88d2d03e6066401c84e7079e04f609e8016828706d4004814303860f9c2109323018a1b7c11d938f0db94c8e0e181b502860f9c2108e2d044a02249c9817b00fa016435680ad0e16207c37f93230dba37c496486dea647050c1f392db80122d36117938e884305ec03e82cd084208bc99180890d5a10841f4832b063a00cc117822303be47cc9c980590d7a02b496d870f0e221c4c40787f50fa21e443b987f705e20bb492a821113ea4dbc3088b4d049e37d29b7c29100ca16040e94b4d80b218441c1824f073e37ca210c0650112002421080c301811086111806503be1ab48f980892726002402c86bd015a1c443fa8773275a0bb492a91d1277208441f280c1169a27d4210824f1be62bec1cf8df4a5b74e4c1118059015a1c2c40f86ff1c060224356847d259307e49b784e69abf00f403843e78386050c0da93a307ce357c06286df04624c8a6afc1b50286070c9d183e71c5a022435683e906560c7410b91f3272605ec03e8059015a1c3c40787911abe08c49d792c90b0e4f0a6afc1b51c5a01649bb8dc91abe387a1f3c6ad042e19448f986590b52077c9c9817b00fa016417082cd04820f9c05680c525ce11f45a1858725b50f9e10b86510cb216a40bd87110fea1dcc1f382f116862d243008b4d12fe070431d8dd487cf1c443fa87730ca219642d483e71bad4e8e0a1800927464e3c99153a3838606d49d18e2d044a1ab40a191f301124e4c0bd807d00b202b4387880f277a4ebc92a91d107d20c749df8587257e363a9e1d3331b8d4ebe7108dcd275e37d29dec143275b00249c7c0890d5a4e3a9d1c1b50ca21ab40a191f30cb216a40e1817b00fa002416693a316862d2430093b916994e8e9d180c508f94e8e6eb82230ca21ab48f986590b524e4c02c80ad0e221fd43b983e6a71f036c727d3a307d10f9e5a182f1038225fa0e1c6ad028647cc00486510cb6070c1f3935f2522377411d82fd055a355c24e8481027e2ca21f3c1b5038638b40a18089272605ec03e86ad07ce393c10b8237045a0fa49bb8dc91be20cac2c380cd03b64ef470f4e4f87ce050c35680890ba938b670e8e2c8387050c04481b52726) (ReplayFast.packedGroup 6 0x1d6c98e8225264602b471992df1c454c8e09b816f25c6365c15682fc9c670c8c117806508ea002402c870f101e1e441c3858103a200ac06d8e32a63b4d7c35685370a76194432d8ddd25bf153c17e82ad09314a961179338a39308c49c74139827a0dd40d28e2d083201f400491c900b2050c7258791101e1c3c09c80ac9c9710641ba86ad001214ec23a853700b2392c18e832325424b7466d8384a5431ab492951c9842e0894114853f05f23704186808701b6393693280c09c97106435680090a7611d429b805907020e1c1d0858726ad38c60ed89c49a73087c1148dc4827b050c004865d0ca20b8409e80c3019603340628d931a720b3468a80831c6238cc9738d9d1b36363c03392ab0eb20ad46a88da51c7f0a6471cc5d714bd38c609e80cb018a345404180cd1b2634e416680c3001238cc92a8e309c6701949a84e3186ea196432881a50b5236746d28d8f0bae0f9a69ccd9105e234520d3cdeb05e234c20d2c6590ca234e209ec1a7027a1ab48f992e702a6366a09ec13d0286069c0d2841913ca4c72717c23d26fd279604486ad07d20cac01380090a6e0f9416681df05c21aec35e875924aa153c211841d04220c641e588a515ee27941278ad2914b0e841cf8e328797348c0a98d92827b1ab40a18009034e14dc29d847501120fa4195831d07ca0fac8f981a5044605e403e8059015a1c2c387881f101e1bfc3c8871b079638bc01f813d03962d346fa92e703f2024a09ec1a701121ab40a183e9065647cc0048537063a14ec23a81a5044601f40bc8059015a1c3c4078791079638bc01f870d10421b6c0d1813c879701641c083a1073e153c71941a7834a0b340bc81430012016435681a70a7614dc23a853d04820f2c71d80672556358c07081030e2e207c39788a51b3a065c0a983051a5637dc041822f1c6936ee11e93b0914b358c170865d0ca2373c15a84258532298a1e5c143034a069c12086ad001214dc29e82cd044605e403e841507960f4c58388a5114e38c46dd8d5f0e2e1c742118425103e1fd46d28b4501821cbc3a6822f032e079c1278e029b7708f46dd4e31914e229400482e10cba194471887590eb6338c6eb92ab05320ad452f4e3185c2002432e86510d7638c495582b5263e0c645714e3185c21aec6fa8d9b0632372e1828ae29b77108c30b4759846638d2120c6ad001214dc29e817900b20dd4208875b19b64ecc6ce8233047a37dc6e781db060a01cc96f8196834f06941118179028601f400480590d5a02b4387880f0e3609043ac8da91c764aac0d38d628eb309040d2822300fa05e402c80ad0e1e203c38d814300121ab429d84751abe36ec0e58759036a38ec9558d629b7708f49d8861b0b2638fa6afc6ad001214ec23a80592532338a3acc6ad0286002429b853b08ea0694111807d02f20164056870f101e1c6c38688210e920b340e581a303d20f440da8ce30eb2351430984231619351602c85811b4e076c943475984661d62671ce41255635aa0dac17900fa06d23acc2e10012197432893391c82019c9558e35056a35ac14c886e84830694111807d02f20164056870f101e1e443868821059a050c29280090d5a1a941208da919c614ec29b847519b61d641c04cdb8742153c72147598e9201f400a832503d2078c28582df0b9a4722176c0592679090612082ed1c9208f49d942ed834a088c03e817900b202b4387880f0f221c3441087490e46050c00486ad0eea351411e853b0eb214da120ccdb034a0b341208dcf1bee076c4bf4241834a088c03e817900b202b4387880f0f221c3441087490e46077c170814300121ab43ba82ed0a7614dc120847507020e1c1d085810c26153c3148e4a99b7336c1178d45276639226a2c1a5044601f40bc8059015a1c3c40787910e1a20843a4872302861dd41764cdb86ea19643288cdb1c9234e611986170c3618ac2d24cdb834a088c03e817900b202b4387880f0f221c3441087490e46050c00486ad0eea0bb429d853704661d6623a83810a9e11f61d08e4c85db002402c86ad0a7614dc23a8381070e0e842c0861b0a9e39320d2c179028601f435681a5079202248f983e507d20fac019832b05da1b7c3a7936303e207bc11681f308fa48dc6e68df51c5e076c01f92e70eb24dba23ec6ad23e6106471c847d1c6e00fc9ac80928dbf4954180d2a11a3d0bb635680090a7611d404483e906560c7401991f305c20164176874f26c607c429f822d015a1c2c387881f101e1bcc3c88e3706024ddc6e6430180b20e041c3839f0b0e372a176c6ad001202241f4831d0792016497f82ed0f22203c38780ad042e4dfc9cb41a582f2050c004829d1a72069420c875b082a351403392ab010e1d3c67392f7053236749888df7045a38d20d2cd39045605e40a1807d0012016435680ad0e1e203c3c8871b034a4d7c6f183011bc24aac0d38d5686034d7c19182ed80120164356853b0a6e11d41c083a105d9069669c822b00fa05e402c80ad0e1e203c38d814300121ab471893231b76072c0d28e3b25561b7c6b141a5828605e4115807d00b202b4387880f0e36072c27584e30349072e00480590d5a37349558d55034f4a9429d41a5810e08ac02c80ad0e1e203c39f871b0e16207c3ab82e100121ab432e86510d4a4db405e853b08ea4ddc95582b526f6076c6af81ef03e6))))) (q (q (q (ReplayFast.packedGroup 6 0x37d4951933326be352c6ec533380ce37c4701822b02f204e400486bb0d7a37149998dff253214b46ec84750a524dac29e80b526af4d5c30e863f0c220ecc2c08396a6af1ab465786590ca232c421a86010766168465452b785da4a9409c92df26be4ada952c2ed0272002435692a4a5471ab4951535183b64f0a99cc1ed1bb94cce00486ad0a76124423a937aa603002421052a588424a9296fc3750ca219642d486ad1b8a0a9c701400580fa0164056870f101e1cfc38688210e461c2c40f87570de604e46e08ddd03b636bc0388581000600143098145038a1874171825ea56f1ab4952d36116614a766ff84811ab14a6e3568cb0a5334c4c6f842ed85da08bc03281390012383a93ece2d01b64e3c93e80c09c1f1ab406d8e0ea4fb0e14711526588ea01646f084912532355a91bc6ad1c7a379c72891f3059a4c047224e0f924203026dbc32307b9357e3568c7e9a731ab45984aef8902040a48ac17902f638a2302c13926250bb6176823100120be4186926502721ab430280db271e070c0608dcf1c3a021c48c85d71b811816176813903863874118800905f20c3493286ad0c0a383c8f980db1c22030404389190bae376a302c2ed0462002417c830d24ca04e435686590ca20dd40d28e1d0b52161c48a8e3488ff002411882f9061a365223ed29b01590bb617680db0272002435681c31c5a0bbc710806723e6388c1c280c1045a34e21c2c6ad010e4e2c48c42ef9c5a0ab46e442ed82720024356865d0ca205e417682ef0a6e070c29e83851ab647cc95582b519ce072423e92f705322ada23ecd5f0e2e369440f933c870b1ab40048537027204dc1ba84190eb602241f2938f23a2153c20e822d114a4dd457742ef8d5a070c9c98e51083210543028d3a85db05e403e805905da070c29f80ad0e1e203c3c8871b05de392c0e582ed02f201f402c80090272070c29f80ad0e1e203c3c8871b05de392c385881f0e5e1bcc35685370a7a14ec23a865d0ca206d46db92ab056a35440e4819685df1ab4004853b08ea14dc02c8d5f0a9e11f41c242ed8272002435682ed01b62cc448e892101820b349b842ed82f201f402c81c30a7e02b438887f50f9e1c3441087a30e16207c37981390d5a4a741ba82ef25061ab48f9837500ce05e403e8009246e0bb497f822d08fd48de6f3877581b649f2176c06702f2070c09c80090d5a1964328852d124214a423a853d01b6030411682ed07364e12176c53d027201f435686510d762fbc17683d707d60ec42198de50eca12a465942ef82f201f402c80ad0e1a20843d187490e4604e435682ef246e036c16681a30eea0f5c44f81e307d602440f9809d1a614a7609c80090d5a196432885a91a760a9c94e4dd18a5a32a423b837f1ba22fbc1df8dd4a53b04e4356928305dd0ab635686590ca20dd4156528f8f1e4a0641087a2a4fb021c11680c09c9b02241f24d3b8d5a19643288e410b5232a45988caf123a18041668cb11bc208b469d4daf80b202b4385881f0de601c40028da69a77021c0f6826b018134e669d8ddc969b37241538e2c8def37041788d1c870b0dd41c08385063a0c8c95092dd1c910ab62d482a78b0e32a20a1cd2505e2377209ec179027201f40098323028a0b341654139801204f409c80c3019603340628d971b26345411882f901060c34726413980121aec1538143027208ec947413982860a9c9af8139027a1ab47108df123e636ec920931b2539050e15386ad0286002429b8069045e1bdc94082fd055a153c09946f7848604e4153822f1b5e00245a6813d26361bda153c1390d5a050c00485370a7a14ec23a813725be17fc95293391a72153c15391f325564b8c95b933324fa4e6c9548ce701c24c4469382910e2e0bd440f82ff267b1cbc0cb527d80fa0164056870b0e1e207c40786f30e364cf411b935103b649f40368d570006040a9a8cd5901c2349a99ec00926050a9e328865b1b9a366c6fa849902de0a9c7075339a54a1ab40a180090a761974328823105f20bf41869220a54b4b7c2ff8139027a1ab471092a523e64c6a96fc13d1c5a070c96f93239c5a4c2611f800905f21aec981831aa5bf050c09e86ad001214ec0e1813908ea01f46e48e211be2365c8f992ab08424c240b78e231aba377494e83d301c2068c693871d0fea1d3409f81e88def1bdc94e52a58a7e4a7609c81430d5a002429d8475027a01f402c8e2125563574070817712ef02b494e81028273050c35680090a7611d429b813d00fa016409c8977254a38b436e84191be24b7c6cb821f074205bc003c0ad0e161c3c40f880f0de61e44037800707014a961ba86ad0286002429b853b027a194432d823d0c36164c2a78499273e38aa4bbc13906ea04f40a1807d00b2196432892a51c5a16a420c8e4b1a721e44407870f015a05bc0a08d931b1e161c0ed8976a54b0dd40dd92a5082204f4719823f263b388c92a8d2502a6365a719c3751c6506ee32c8651042e06ea952c37502861ab40048537027a196432892a507424b7c11f81baa5bf153c71252a582720dd40a186ad001214ec23a807d00b24a94056870b0e1e207c40786f30f220e0418e800706464a840388df703b6373a952c13d02de38cc11f8d969c67196432881ba82730dd43568143001214dc29d813d00fa0164328865b02722d3411792a51c5a) (ReplayFast.packedGroup 6 0xf3e002923b001236249c7930a8483194432c83750b520a7412042ad80b235ac1568dd6870b05f46b58d6305db175c6ab42ad8532040214ecdeb0b0e3702120cdc11aae0a6456341cb844e370209cc381018749c437940ab800a00243568d7b1bba0214957814e80d705f40c08d67248e3612002c005019603346c9806b000a032c23f406b800a033409c80c3253204e405581cb001201ac117806524f901ae0618139000a031405586ad0396349471692551c46175c10189b3018602ac7168139000a031469292551c46175c356806b17d20ecc71542039b9238b435686590ca216a471085871949072e30280c38272001406680ab0d5a030c9e08dd901061d3c96f8df5136e001406681390d5a01ac0e58bee8187002409c8005018a050c06181a780ca08bc70740c3800a031437b80ab034e002409c80c30d5a0ab469d80671242030411689b7000a04e4356806b17de0ecc6f441cb87663802055c1c3000a004606680cb1b25001609c82ed000a00440558e1d0dba04f45a692f6815700441769308802304e43568011250602aa0dec30515b502ae00280ab0d5a4c6c71691f30832356a055c011000a002405580651b7608f49bf81bd1c42104471141bd8c2e00249bf81390d5a0b349d98b2b113e0f340608427160102ae9528011000a02a4055800900b21ab40de81cb247237247148e2103b614ec24884751aba038469387170e3a207c3fa86f30e8201b495e803f0b02387a0e5c1bd254a0044176813900121ab432e86510d760b340e58319028a2b6c15a83052556366a0e5c1cb0d5a04e400882cd254a374c0ed89748397001495292f503b6004416681390d5a25d20ded2a50022001420881bd263907260a98d24837b001420b841105da04e416681bd13ca09020dec1df0d5a1af47229255042234b40fc89ea828b07240de4011800a0bb409c86ad0d76004409e8145083210546ad8319273647cc71181bf860a06f20ddc6ad1b59051635686bb1c5a37ac043874f1bae0c646d281db060a261209ed2a91c05004600282ed001210846ee801125fe0f24209829d1bcd004636f8202800b0bb409c8d4b000a004436e93510d5a26da008c005001208fc17e922d00220a9470d4011800a06fc6a58011043200240028015847e0bf414882f905fe01640ed92490e76207c3ab825f0c3a185a008c009000a0bb491692b71bd100166a582ed027201f402c86ad037600149af9241015a1c3441087490f46004409e8145262638b471091f31c460e142eb83dd07b600541f581e503e607e469280d50139051609e8011037601f402c8d4b05da00149af9241015a1c3441087a30e16207c37f81390d5a05147168db71c46022492a92c91a490516302813d802206ec03e80591a960bb4002935f248202b438887f50f9e1c3c407871b1bba376c09e8de1028a37a403283b30b2e0e5a0a2c13908ea49942969236827b00149af8ddd0376352c17692410272002435d813d03920c640de413da6be01f4356829105521d746ab853b01c20f3a008c1bb00fa01646a582ed000a4d7c92080ad0e1a20843a48723047a04f4008861b0b2638aa008c23d00ca04e403e80090d5a0b3444f81450022078c0fc861b0182164c06a8d2e827b08f49af861b0b2637a2002c1bb1a9604e403e80590d5a001429f80ad0e161c34387881f1042203c37987230e921e8c39f813d039637447108dc91c5a47cc0ed8e23257a0f742c083211c3f475c70f4dd1827214fc0dd807d0d5a0b3459581450022078c0fc92e71ba24a546eb4dd1837601f409c82cd028a000c02c81db00d9072e09e81bb00fa0164002853f015a1c4c3e887f70e221fd43e7870f101e1c6c176813900121aec35e8dd11bae37346e081cb00ce374c9b5852d0a5202d423a853d26ad37466a58139169b1ab40ed89b6827b06ec03e8059000a14fc056870f101e1cfc6a5813d169a0b346e48e2d03b6161c95e4b4d827234e209ec651000a19641ba85a902721ab45a68139000a194432c83750b5206ec03e80590a7e02b438887f50f9e1c3c40787910d5a04f46eb8e4b1ba2374a09ec13905da0014328865906ea16a40dd807d00b214fc056870f101e1cfc385881f0eae352c00481db027a021c9b580b51c6e1874921825f03e607240f782910332071271bc6510cb20dd42d481390d5a0a9c09c82ed06ea01f402c80ad0e1a20843d1870b103e1bcc3568e3723a2392472983230776496a09ec6ad054e37aa002c1bb05da01f409e8005276e18146e481a31a8a184c165c6291c5500161768009000a10846ee4005837604f46a582ed00fa016410e80ad0e16207c3ab930125fe370400281db07360b2c30e93a71b210b2e03e8059015a1c3441087a305da04e430b8613016a3514218801524b106ee0bc816f1b2d04f609e82ed276e352c09c807d00b202b438688210e461d240dd8dc9059a051400892fb03c506ee387880f0e7e1c2c40f875700b2076c92492bd05221604309861d0c52097c0e48e2a827b0dd46a5813900fa0164356935b037637740bc80ad000a1c341cd839f104237a46ef87230f4618a48e8813d0c2e0b2c05a925b87ae0fac2184d4b85da352c92d8deca56f08dc9b54d4b85da04e403e80591be205e49528e03045602b4386870f0e221c4c410880f0fea1f4439187490f461c6c3e787f7256e)) (q (ReplayFast.packedGroup 6 0x402039c00500e24cbc03980a982e2365a039c0ab00e237c4002932f1af61ab40428009029e03946a18011078a1bcc40f87170e16086c04080dd00b202b4081841308ea14ec714407181560014004807300e24d7c14d8e2f015205cc29692471ad902a635691f30112001400484270d5a022400480a90606001400480590d5a35dc6a792971b12033420c80ad0e1e203c3c892a1063a0cac6be839f070211d4240853b1b0902a60028059248e35dc94b8d89019a1064056870b103e1bcc950832b271901c6356807323e602ac002800900b20a4c05180a900d614ec950852d08ea0c741959247091635f46bb8d7f1ae2229401f81db027201c2149c0ab0c3e1ab403991f30792001415692a31afe3734066924705250ab605580730d5a022400482ad0607053c01883e8855b187c0fb83c9000a01646c48d771ae24b5c20c80cd03b64a841958d7d073e36bc374800d038d07de35691f3000a002402c9363254200c419592271afa35dc6bf8d711aea00fc1cf80cd03b601c4379881f0e760c0c95e4073800a48ec03982ad26be0f6c923838500e60ab49af83db0d5a0214004814f01ca037401880ab0022491c9cb81f700b201a423e8e3b1ac6351c6f1803b00fe11fc05693930b26391223fc06500b21c2c387881f101e1bcc38d847e88fb01cc156935f07b61ab40428009029e039406e803101560044923939703ee0164034808108fa02b43ad8413082a39442c9c53b091204b223ec00524764d7c176806500b21c2c387881f101e1bcc38d847d0bae378469e803b08ff01bc6da810288fb1c3c407871b0e16207c379806500b23534720803b00de040c1cd84751ca6165c1ca42ad80e614fc05581f70ba20ab221ec2991aa50ab600280091b1235dc6c08d7f1ae2020420a82ad02fa01ac9558d4e855b033402c80ad0e16207c37980cd000a2acc6b741f780e602ac002923b03ee4d7c1ed924700220e141ed86ad010a00240a780e5272e0dd43ad8059055a10f46f18d4700fe00ec056870b103e1bcc0378cdb0a6d10f635680850012053c06e9247272e001491d805901020bb4056870f101e1c6c927853a855b0f6c35680850012053c06e924706ea1d6c002923b00b20ab404080ad0e1e203c38d82ed087a175c4388102887b01645778de685db0bb46b542ad80b2378c6b18e4500fe12044bb42419bee37642eb8e0283ef01cc05581f7248e14b4055807303ee1ab40048651248e0dd432d83e500e614fc05581f7010a491c00886ad0012053c06e83750eb6016423e80ad0e1e203c38d859300e602ac29f81f7248e11f435680850012053c06e865d0ca20ad400883750eb60904156931703e610f223ec65b0ca20dd424e86590b5202047248d631c8a4b742408904887b076c1ba86510cb216a402c847f248a161c5a182e308f90ab66fb937d1ab24a7404092f2848307dc923801106ea1d6c02c843d04820ab46fb807f03464b749dd41f786ea194432c85a9000a36246b88587000a38c46bb4073800a002403981f71b7649ac6bf41f7815601cc0fb85d1801249aa26fc29902110a4e6728d6083ef187c00280090d5a35dc6c08d7f1ae203340ed81f70a7612446a7817d0dcd07de0028009084235d40d1923b0ba217640408d7703b6033466e80590d5a1a940358d85254e369c0568d450e1e184c407861d0e7e490c92481f703c219dc1498b3109ca137c8e34073801249ac039452d82fa05cc6a8443d86461044040861f0d5a0214004814f01ba491c02c80ad0e161c34387881f1042203c37986db0e361cfc21e852d0b27355497881028a5b1ab40428009029e039406e924700b2068c00b803b1a7e34cc0ed8299249110f635680850012053c0728dd91a7a0f146e043e58a76181429b4073800a360403983cf847a186c2c98d8680e70c8c20880ab000a35dc06680090d5a35c40ed83cf0a6e01cc2a78d8280e71ab4004853b08ea01641d083810f1a207c3798072879f00146b881db1c6608e46ba81a30822020410e80cd00b201ac6d383038ee2361a14dd3b724823762055c0052476002435681c3053635ec7168085029e00c4181829b015608b46ee429b8386002414d935f045e49ac1e7429b800a0024356829b07ca02248f9842787d235fc018814e87cb0a6c0e1800924d60f92156c00500d61ab40428009029e037492380591bd63944156807f27261c743fa8711084e02b21f2c005001235fc1ed80670ee90f7630089ce8537070c29f80050012016435683dd0a7611d429683c901120f941f483eb006600c418e832b244e35f46c48d7125ae00fc1cf8419070e1e343c78795103e20843e887870db61d0c1a48347269a001491d85e10ab6337402c86a5252e35d40d192bd25f2005c0ec829b052610f492b452d8d5a00241ee853b08ea14dc1ba81c30a7e194432d852d248e181626184988a5b0dd43ad800500b236246b88d810b0e0c8c1c38d6f0f2a066c0ec87d10e86071a1eec651038619641ba85a90a7e001400480590d5a01ac1ee83c901120fa4018831d0656489c6be8d8925ae0e7c20c8383127e1e44407870f015a031492a8d1087bb070c004926b07b911fe35680850012053c06e9247000a01ac6b588711bae0a649798427819636921eec6510cb20dd42d48005001236246b883db01b6161c043822d127a03021edc0052739) (q (ReplayFast.packedGroup 6 0x2dc05f816d00d635ec6c08d710102017411381c30396362417881ed03e210546b78d1103e6007c02180a9002a031c6b640a9800a33bc1f691d51af901ae054801100d602cc15640a980d6004405f80b7000a197432881411a06373c0a782b51ac60a649ca8de303e202a4723414f828200140a78d028283070c0358011017e02dc32c865102820bc40f8803304060a9a0a0c0110cba19440d282b5038601ac05980bb02820ed40dd8292853b175c9bc42938cba194415a814106020b3496285d7263e2b8c99f8d0c840702a42d091d2834b01ac00880bf016e062c03883b5034a007c02581f10285069605980bb00ed050e180931309d23684055c1531a5901c600291d919e24c4c67b82f102a633a2035c07d002205b496081a50eb614fc0358e231b9238b471093270646161c0388d5d01c202ac2eb81431b66010c00b86db10421c343c780ad2566031c93f40ab8ca237240d28e2d1c42161c32c85a90526080a038c1a51c5a03fc3058d9709d2080c2eb8153028501ae03581a51c924b7432886590b521ab49d0813f195101ae00881a50ca219642d480b30176197403582b5053a01c40ef82f105de02ac6c781530ded02ae002829919da02ac6b442ef800a0bbc67a80ab1ba90bbe17782a701564bb2177c6ad14ba04fc55742a7800a07de674815319e101c632886590b52050403880ab03ee375214ec6510cb216a40028d0b0156394a035c6510022069432e86bb031601ac08e82af062e00240a241f785320a741668d5680e301c40e4c2cd1c7105060028cf7059a0722054c0d7004a007c039c3b900ed0046008808725b501ae32886590b5200143568cf51a1634048ec82a6802b4b3c04940118cb219440088015039605e40bb89151c4637246ee8e2d1aba4aac2eb85a91c42080c2c38141167d00560398d7b02fa01ac00a8d4e80e705e40bb89151aba005695581a480234a5c00280150386072c054807300ce004467e80d703ed0ab60028cfd00ce07de1da810980ee00de026804b1a19004632e8651056a0b340088dcf084a358a008c65d0ca20ad400882cd0392035c01b81f7053236a46b5408d89d2350414c8dd2806f0b34356886d10de296c52f83d309d20bb42eb83d501c2375c72881a30a7611d40da81090e3a1fd4371874d002e078c01b808d03e6025c69840738152070c0e58651002a001432d807319fa388c71685d7040613a47148e0902520a9624c934a80e719440e186590b5202a40e5865d002a0ad416680731b9e358c72492dd05322972039c0a90386072c00a80730d5a194432d83e4853b0a646b08d6b05da0f9a0fbcda91bad07260028cf519da38fc68540a98386072c32e8651002a0ad400880050d5a33dc6ee8de31b82355c6f5806101ae0a6420a807106ea02a429d8475036a0ed46c880c71a3e06ee025807681531ab49488ab680e319643288de10b520a745634015802a070c0e581f7015200440dd8d97076a01c40e441bba5560dd40e59297054a36a46e78d9d037601749c9931309c20ed40568071018e34aa152d2ab06ea34d498941f78ca219642d480a903ee388c6e48e211c5a0bbc2c385d7052704fc59f41f7859a4e8416686510cb216a406b80630156394c2eb8b3f25da3752039c2cd1a2e01cc72841cba7324d220a7c11d1c2102ae31d83c30b8648ac03b40a9800a1ab432c865119ea33f46818d0b059a175c59591d9255616a41f38d008147047470b4073859a13a469c40159bc6070c6f584151b8201740028cf701ae35d400892970d5a19643288d91002a02b40638d1f0106012c03883c3076a168497693831bce14dc20e809880e3012c06b806300ed00566f584151b820174356870f101e1e4400a92ab0a76378423a8323053a0e1a00ac7110fea1f3c6f584151bce13a46de40118022088c1108dc88023072c6ee400989d2385a002c071000a002411d82fd054a4c340388293000b002435680a901120c0c054808900e2001435680111aea08dc2ea401180e600146bb8d7103b61ab405491f3079201c491d86590ca2004470e85a925ae4a244ae925524e5004600880a3014e01c40048014815301c400486ad015202140a7802f255a02a4923807101563874008800524764b842eb9304815701c40399308815301cc00880a3014e01c4002800900b235c46bb81db0152021c926823703e207cc17c82fd033249da054c0050022028c053807100120f6c00a8d748023174400480a900e2004405581f6802301c400491c9002107de054808900121ab418180a900e61ab48f98071000a016432c86511ae235fc6bb81db043607dc70e85a90832161c9b4884b25f902a62e8807101520a4e00480ab84760bf415280051af102a6038865d0ca202a40559247002204e69a99319061a0aca055c0cb000a35b2054c009015249ac0388009042e0be40028d7104364c846bb40a98ba201cc03882e1000a35dc6c08d710152105499140a983b600146c0808100e2002402c80ad25fa1c3c1ed8d75101e08fc39f92d905f901ce038800500121974328823105f20bf4186932d056501c600280090d5a01c46bd8085029e00c4994800500e24cbc6bd86ad010a00240a780dd004600bc0558011247602040398dc926be377414d85d71c5a08f414980a900b204e40564293882236ec710413980b21c3c407871b270e) (ReplayFast.packedGroup 6 0x4dac08ec11d031d044e6f880cf00ba086c056870f101e1cfc6ee811302820b2c6ee86ad0d7a2cb465581e1041e28da0a0c21b00ba187412a86130b024af2089cddd0d5a1af456d8b9903c2083c4ff40ab859a0a72046c601195101ae00886bb0632044c05580bf016e1aec0088319011a1974328806b03160ad40a081ed036a363c6c98d511b160a640eb896e836b07cc32e8651056a051427184eb0c3e05e403e86a5036a0c14067932507a606f42e985cb0392337c6aa8a6d052a0b2457441c980ba49140eb843d14d906f66eb8dbf00ba075c92241b58cba194415a8dc526fa298c09f81448283197432882b50d760c6430f8141036a363c6c88da51aa20a640e441b5828a05e403e8305019e4c941e982ed00b602b438887f50ee606d42eb8dc1053229b20dac1791bae37ac14c93aa828309049b0937880d71aec0088319000a01ac1498cf881571aec00883190156044e6fb8d9d060a1ab45ce813f15d102ae008808d000a1ab4089806b015605046788061009603446ca85370a760c0c0028cf10986194432d811d0931050630f817900fa1ab418280cf0282375c97b8537020a1cd43fa8711015a016c96092ab1aa90506067830502f201f4356805d028210540de80ac834b041429b414180ba033c182817900fa1ab429b853b08ea04143998735101e1fd438d8711015a104467180e109bd041629e81968157149430f817900fa1ab429d84750156363c6d2939b1a2a017406480ad036a1c3c6a8880f25561e4495c8d9a8157033c95f817900fa01740a98d31082a06d40568d0f0e1e4b5440783230b0e1e441c3406b8d76004418c808d00d602ac0d28141020a374a0d2c6bb0632197432882031b410506068804b0d760c640a086bb0632041418280610606196432885a91c7a161c5da41419ca213a40df40ab800a1ab467891d926e501ae35d8319054e02ac1538da109d201ac09ec1231a1902ae08280aa82271aec18c861f000a1ab467c8dc51b2604f47018061020a37fc089804b01a214dc29d84c30606194432d8499000a33e408e8dec822701740bc807d0d5a348c06380ad0e1e203c3c8853b08ea06d46ac92ab2575041632e8651040502a60028d0b19ee33c42eb82cd1b9502360468239010e07c40cc80110152373c6fb8db91b3a01740eb8305019e47bc21040a980220234043823903da07c40cc8025003e07cc32c8651084202cc30d86170152062c0828113055e0e12089c00519ea33c49728d4900ba0c148f741058b0206640198025003e187c0bc80050cb2194467c8dc51ab24df4157805d01c207342d28743239e1f4423a871f020902a605986bb063200cc012801f0c3e05e403e86590ca2063c08980a9055e169408791ce8153001468384130151044e0598033004a007c00286590ca233e46ff82af09d216940a28113239d02a60028cf519e24b946a4805d060a4912046c011028202340028d03017e185c30d80b301761aec18c8d9d04a6078c723408d828202fc30b861b016602ec008865d0cb2194435d8319011a062c15a80a9034a0b340f4804b03c60e162d28303876a01da0f4c00519ea33e46788ced060a0a6452b41e380960aba0d2c0bf0c2e18a46f440a98d76004418c865d0ca2050405f861b0c2e02340c582b5028a160430f817900fa1af410886291bd20b341e580a91b1e4e9468e40a980ba068c05481cd053235a2054c1a300ba1d0c39f87d1101e1c4c3a581e903c60f4c0fc93070159023635d8011063202a40468dd309d20692157c5b300ed050600881411bc60b346fb86bb063236741828ae884a7378c6fb86bd27510506008861f02f201f435686bb063205046e08dc51b1e0b3418280cf112a2b8c56d83d309d202b46e981bd8e1614dc40f853d2679050635d80110632187c356808d0a6e14ec2a784750282035415782cd070a0f6c02581bd07ca367c1ea830307ce094c4bf43e795c60f4456a8407084610746cc861315a60e746d185911b350f5632e865108220f4c1ea8d9a87cb01841828ae307a22b5420e807687b7153c00286ad19e23414972830515c62b6c1e883d315aa06d4203841d19da33fc56992ab073a34021c2c011011a187c35d83190d5a14ec29b8141055e0b3406a854f1b2637f40de83db070a064c57183d115aa101c211841d1be6184c569839d250d0f6e32e865108220f4c6fa83d595c64aac15a931e870b001467c830383460b3402e817900fa02b438688210e92078c177c1f325950abe35685370a9e14ec35d83190c3e37646c88de5060a033c0de813f15c60f441e98ad50b06101c20e8de11bbe0e7456941bd8cba19440a281110569050623a805d02f201f435e821106020b340d183cb028206f468a81f9019227c40f183d324dd06f60de82cd02820c140678ab115c607e41e98d0d036a045c68741bd800a33c49d28ce881471c44056408d80ba1aec00883190c3e05e403e80a9029e06f41668293034a13a46d08305019e2b8c1e980ad0e221fd43b993ab014602320d2c6bb0632197432881a4852719743288dff040713a40d2c06b034a05120dec08b0d760c646ec8d910c0e06fa0d2c11d0569053e35e821106020b341e5814109d236849d28d2c82831ab456d89eb060a07e468a40a9800a1ab467b8cf919e2476416681bc80d7197432886bb055e0c540a240118022)))) (q (q (ReplayFast.packedGroup 6 0x1aec01b83190022491c00286bf0ca2196c0508d031bee36746b183050252390c93581871c8a155c24b84790a822e1a050c03700d64d7c14d80650d760c6400880a100e2048c094810900b605f408e80bf0166061c03b839b01ba02b469b8d9f1b42037c23c8112815b05f405680a081bb104c9da40ad810a1ab40a6805b0102019401780dd039e0744148858102021c743fa87110f2602b406783b5256a37fa08ed26b0021044e081871d0fea1e4c8ea83b51b32366c19083808213020401b935f05361aec18c8011248e35446ac8305022604242088ce71b763582089d35f00be22f46b08dbb05d902860409247000a33e49728ced19e2016c0be8305262a33ac06f926b030e341c20980ad0e161c3c40f880f0e5e1c6c0cb810102060a44293814480d700dc0089247026e001403580a1265e33f47118dc91b2e37c40b881230102033c10d8d4301be04a4712926b030e38a491c80a988f225da050c011006e491c32e8651056a1aec18c80a1015104269238d511ab205cc0678305015a1c2c40f872f032e35942a08d67030e49aa054d247000a33d467c8ced19e20a641828d4912c900de01b935f00ca004492381370cba194435d86bd02120c5c158814b0ece4d1c10980a9003e4c540698077021b0f040974109806e08bc0328011248e04dc32c86510cb60ae43b3934703aa007c0178033244e02cc0c380a900ee04a424b91cf03860f0c2cf40a9806e4d7c0544105800a33ea054c0051a0633dc2eb81c31a1500de00880371c46021435680a9026e491c32e8651056a1d9c6ee85d7038638b201bc011010a1ab401b80a9845a4e0201bc011248e197432882b5006e018406b807100ee021432c865b015206cc8ea83b5078204bc19d80e5006902a601b865d0143048c1464071810a1ab49a0406b80b601746aa4037826e1d9c92380050d5a33d46818cf119da0174113808102e60a640e18d0b082a175c67b931705e207cc6798ce9018e010c00a83d1156d0046008935f006e0f3c0e5403780220194002803719fa0364084800519fa0f0c71540378d7601ac18c801126be00dc6fb8d9d1bc60c144e34037802201ac35d831900e200dc05080a900e203649af86bd041e4b2a054d35f059a345c35e82111c06369436c8ab08143036435d831926be0a6c0328deb01420ed40dd830081434d7c6ec8d91060a02846f380cf082a03640bc929700ca1ab4328865b1bc2017c056870b103e1cbc180804b020a14cc29b818b09320f0403b40a18d5a4e2201bc01100d61aec18c807100ca08f46dd8617014200dc06c86ad0ca2196c03b83c108520722050c23d0c2e187406c8dbb02f21aec18c935f05364a5c032814f0116020c060818f021a051427483911b4238f49da8305019e017c177825c80e34d7c0028cf9015208f430b86291a1101ae0088005038601c467e923d00d501c60e18011000a01c46818c7b00d501c60e18071002208bc03286ad0cb2194432d80a101ae044c035863b0b3e074400f802b00ee38d41e08429037901ae06b822f26be1aec35e827704e60c5c03582128227035c35f86bd076a01dc00d80210096013c71a91cf081e14c421740ab871a1262050d35f000a342c6d48cf680e300449af9297000a1ab4328865b122a01c467e8e231bba365c71480d7082613a40e18e2d1a52175c48b82ad1c4236dc3d188210e1a02b40638603023e389424984771abd01c6008822f26be00140388d03115604747084071922a0044117935f252e070c9cb807101ae044c13781f3034a069c0a180a1028239446f385d7059a02ac0f3829105521d2c3708d6682834d7c0a081a79c2e13a49898dda834b104c20a8e5082874d7c9cb8915252e05047288de70bae0b34451926f03cd050627481450552063c0d34113a6be1aec18b814300d7035c11780650cb219440258077057a0f0c1da859f03a900460358d7100ba360404080111af6187c6bb93490d760c646b68173060a033c0a081cb1b12021c20a80ad0e16207c3ab8113248a4e9c0f9860103de06646d341419af635c49a4814107a606fa0a0c0cf02e602040d2861d022605020d2c0cf02e6017405687110fea1dcc385881f0eae0c149d3825d03e606946ba8087238906966c3800519de01849a481e103f20bac5728d11038203440f18ae08283017430b8613047216049b4411383ae35ba035c06b0022388c03e8d9702de044c98d8e2b1be2365c0678dc900ba086c056870d10421d24716800519fa018406c83c3034a01dc6ee801b0281069610d800519fa068c2eb81e503e607e40e6414181b2018435e83c300ee007c025821503dd044e7048df11b2e033c6e4821b00ba001467e811301b206946d9819b0282104471081b50c3a07a405b80bf0c3616040e3873b103e1d5c12d81f303ea4ce20a0cdb303360694067816f0436017403e8da70b0a05020f4c0cf02de001467e86ad0a764aac23a8d5d01c2040c38b881f0eae096c0a981f3039b4b2c69241b582de017435686170c2602fc2c0853b2556071c23a8d5d0e8603843e8871f020505066ee80cf02de086c02e807d015a05040da41c98a6e06f6299818b093106d6067821b00ba1cdc0d2c1d71b650506387880f0e7e1c2c40f872f019e05bc356861d0282185c05f81a48227365c0b786bb0632001467e807d1c52104c27481130472) (ReplayFast.packedGroup 6 0x9c613c80b504e11fc62ab84d508611fb611882fc8fcf135c8f847df85ba2b5a3eec55909bd1f6621c84a108ad1f4e2ac92568fa31b3436347cf8a3e1b1a3e5c51f0e851f0622481e68f7b03940a347b3884e1f5a3d8c2e1062d1eb619881c886e71b24363436986d200841b947a9855a1bb431347a38cc215f23d0c3d305691e7e33e92088a0b14142a3479d8a36110c236479b8f6e1f8c270864b08a91e5622184708f2316e42bc478d85860a3a3c4c35b0f0b1104237478386b611ca3bbc44108d91dd61b0857c8ee71b4c18b4771878a0ad23b7c7d70a891d9e2b180348ecb0f4c40d868a8ebb1ee422b475b8fae1f643db881508ae191c34547578ac6158401a474f8a221d3a3a0c5070e811d563be83088ea74d0c345474f80fa01ec16e874d832a059a3a4c7c7102a1a2a3a1c6d30d8d1d0621d84f08e7f01743ca92c324a20036963800d038d1cee040841508491ce628e81cc852b162c1cb82948e6f014c04c4383807e0e7c1c18735818601ba396c72b22760e8c898472b873e0e84899472780960262370c18301ce051a27ac5fd081d0c3e27a80ec84df08c41378273061e1b82391c0eb028d04060be829902011c7622485190a5e072a38dc3290922479a2cdc5550d8d15d61df85748b3316642cd86648e2f0cd41998664865f0cbc1b5409b841a026a389c3110d8d1c4618682310e1507160cd8ab324f60712387c27f05111c3613986d1062d1c2e06d93908dff0ebc0e446f780a2025a31cc6390d8d1ba690883068dc718f431a86c68dc317d436346df80c6062406046db8a461b1a36cc63d0d8d1a4611886908daf12ec22092248d730c7c1c04691831a38d2346c0e30229193e0c4806301b9187e197836e8c3703648f0460b807201b2303c6370c621b1a302c6f30119180e06a84090131176e97782ae8bb30ca403545d585224bca04dc40b013517462f385848b3b1f9427d44eda40a13b22cbc0d5080e026a2c9c32906dd161616483e906110cbe197832d0cc9160e11f82fa8aeb1a642e3401580f600522b9c05d1b4d15c603391e88adf104c959456d82e2349a29fc1712621139e03d84e68a5b08849694501800a4762036c05900d901be02c806e89ff1a9c2ed44ed8d5213b227ec6690ae113ee3348572838b01740e2409380f6024a0f2c07f03c90e0e02f838287b302041ec438180be0e021c3c05f070d071e02e81c68207016c081410780b6041a080c05b02010f5e04083d688b319ac22c445d8cd6117222dc66b08b5115e335845689f3199c34642cf8d560b3a278c6a909e113be35484ee85a71aac16942d18d560b42275c6670d211156335845489c719a42ba44e18cd215b226fc6690add11fe40b880888fb205c3cd42b1904e0ac221ec8270f59109e4138726884b207c2ce425d903e0972210c81f0f410fa63c2878287cf1e143b743e58f0a1d521f1c7850e590f6e3ef87dc87ab1f7c3e543d38fbe1ef21e7c7df0f650f2e3ef879e878b1f7c395439990061fca1cbc8030fe10e5640187b08727200c3ce439190061f9a149c83105250e1641887ec86771ddc3fc43038eee1f4a180c7d10fed0bc63fa87ce85df1fd43e042ed8fea1cd200bc821002d0bae41087888597208439c42c9905e1ae215ac82d0d710ac641286b8855f208c35c42ad90561ae2154c8290d710a76406864e852b202c3274293900a193a00bc6db002d097636b801684a7038402d9278848301949a342038d524d520fbc67d244507c6364876483df03648e6409f8106027a04dc0830135073e03281ce83db02241f141d380ca074a0e8c06503a1075603281d483d7021c0f841e9810e07aa0f3c6ad09f5078e35684fc839b1ab427f41cb8d5a13e20e4c0670725045603181148133020c04c40978106025a04ec083013901de030807681db02140764147810a051a0a6c0850299070e3568500837f019c1ca41bd80ce0e5a004c3c9001106ee00292b0836b19ec90041b38662479a0d3c0051a1506960028d06831f0014682414f800a340a0a5c0051a0105160028cfe8287001467c4141800a33da09ec00519e904e60028cec82470014675411d800a33a2089c00519dd04360028cfc8213001468440dd847e0302056c5f90d8d02a64018752811b03341e240738da646e2038c67d0d3501ae0338398806f1b0c18a4009802219743288009248e04e2004c009015a4d22004c01100d648cc91a823105fa0bd4004924d04d2185c05b934d003e0bc401b80731c3a1ab40468011046201ac17e818d266e01c2039c6590ca2168403985a8801302a49a48011046201ac99b86ad195e004417e818d001102a6008806b266e35e4035801101524cdc11882f51bb6175c70e861704d21ab469c81e1147502a6008823105fa063499b800880e300246bc406b80e2194432e806b01520aca056c6ad26c902a632e8117051502863bb87a8811b023494d4071820a01ae035801104620c3417c80b3017602dc03882770142012c03b841f013102860088231061a0be4059826f0d7a084a038c01104620c3417c80b3000a09dc31d8d0880d70bc409e8037800a07dc6774011806e0414008807100c200dc923811d016601dc98a810c806f00dc0088137000a01ac9af829b01424cbc67e8e231b2e37c402d8171024602040678d4301be04a4712811d030e38a406e80a88143)) (q (ReplayFast.packedGroup 6 0x1e6288849f096621d49128877012205a4077812e806f0484161886b107e199c28882d70d5601e42f782af240a0b241f3827d0ce614f401b8235011e2464451820305a2241c25f89050966231a047c2d70bde09f40f0879f0bb500de16b86ab0bde0b241f282af0112021447a81e10ab606c42ed829305c204fc21b88ed0e72073446d80370122090c10340798ce6144429e82d70cce1aac044808300f2021c04287b1056a0ac41ed88130d1612cc25488c704fa14440f081b1209640247ad911505d20b9c047815310de104c2a448c7893e020c0428917120e234c11a84411146489446f8f2a8f63022404185dd0be217943d8893511ea148c1b0840e907f144443582d70cce1aac1618801095e20fc46386730d16204c15885ef1269231e25785110cce21cc431c2b1102613aa41fc087095e144416b86670d56020c042883f13ca27fc3478813056217742f288630da21b1c463904b03fe3caa4ffc0871112078488c49eb8abe15ea4f2c893017200ac0e782d70cce1aac042868f10260ac42ee85e510c61b442d586c7126e231c0e09044907f144425782d70cce1aac4f282b110261a3c41f49e58bca213a4e3c13f05a126ce7cb8f8902a63c524d2c75b0a8d264604180870bf6084a4c2c083010e09a410849658d0202aa48ac51f09721dda308c61111c70c0499848df8122238a463c50305ae1aac3338889114619cc28d85190a3a245c47185f10ea5229605b8089010a25dc29c81e2912b199c9a24801817202dc04482fd00211ec62f288e285e710ec22b42358112021428d84430399048609082f304691e7e09f892085e722bc44a8121824200a405b81150f3e0bcc26489568f3f1b344ab42f3816e00a408a812105e5176e3558087010a0b4c6b985da842317dc10845cd90020ab2179c79f12ad0746156839109c104862e688af0242074417088a505e61ec443588c703c225223d8c0b7005204540448085027e1ec2463c083010e0214794903702ba3e1a452c8af112a07422e6c1d1024222bc2e688a5112b231c44945cd810604843628087042222bc16c85030cce1aac05c8089010a185c46f8915124225244c28965209a173415a83d50e8223f428f85231129261604289851f26046482d4985810a020c79a815d2081259635585cb0bae0b241f382d304fa224a48ac089016e00a408a871d0a3a225246fc0b700520454457812103a20b840448085027e237c17987b1924224543d884490916070a48ac0890e3a146c48a892c9287084446bc0b911ad237e09080b90d8a021c041821111af02bc13b48a58d8a020c0438269042106c635582d70361074611a8121016e02e417e81d0914704fc48c48658cc20a32431c865128617ac43148658bbe179443241d183a20bce361933a846b02dc05c82f30106074408c88a3010a414a0e8c083010a08d44524121915e074408d81211322235a0e8c1d111af02dc014811512ee24823d8c083010e0b347af81591f6108d611a8f9902b23cfa375c7690ec5074605b81d1115e02e437582f311261ec4463c2e3118d1ec607f813f010602147c58f2d02ba237c46346eb816e00a408a81d10eee22bc37586d30aae149409f87b111ae23f2452c8a52075235e09f850b05b2199c355843b096213bc1ea88d7085210744a888e90bd20ad248ac4af11f9241617089048dd702dc014811503a21ddc45789150dd604fc4b2892c922b245409f87b08dd703fc16186ea8f63020c04289851f1d1bae3d886ea932304fc041808520723cac0ae8f888dd719cc13e82d9027e0b44375876a930b40fc0ae8f3283a302dc05c82fd03a122e61e9881b0d1d220e09f85db05a121ce2f2888883a322e4044801102321b1c18b85dd01f602dc014811512ee261408c80ef0cce22bc35581d110f221cc16c850b027e10ec15a83c507aa059427781950a4a155c44141d183a2231a4c2c119132221fa45cc8b9130926460e888b6930b046444981d1118e1b4c49648b9805202dc08c811512ee22bc04280fb117221e443f813f095e40fc0ca896510e522e64bb88b9124125de044808512eb11240e648b98a7a074409f8965117224124b2c0b90112021c04286d111fa185c257906920ce413c2eb894892bb00e4037935909cd245e47a84af1249237e16a88de922b21e42578882917322cc25788b8920b021c0429057222e0b348a648df8ce609f41719212919f1bbc22b48c98cfa1a7a3aec75d055122f63d0845491571f8c158864909bd22967c5815d1e5908d60a881531e2d0746041823503a2228e7b28153211908d6042905303a30b8c45741a9846a06a40e846ff934a26641a08990859f0444220846b0dfe12620d8c5e503c20abc97782ce835f06bc0d88664912b036c219425d80ba066c12e46ff86521bfa438c4150646161c1c3486f81c21fe2436c08108261092425c0c9019e396a418c0f7051d20be0c28146905b18ec218482ba38213e2411c063104520a62ad84fa904f209c464834311bd209e1a2833f119d209637688188e6b1cd41c0482380ce1252410c21b043e3eb240fc4e907ad205e10c821b1e95203e2eb83d8901b0f6c15a480b8bae183a404c087046e0302402c23b039d12d622984b49007005c37a47f980b625da3fbc0b50c2d067610c819d03ea07923fac18301ce04523f9c489037909e6286875b0a89) (q (ReplayFast.packedGroup 6 0x12cc25684a711ee242c557c5230eed297e1ff8f1a94bb01940338fa70c763edc52dc1db10aa13ac40d83db0a8a140c3034a37873624141cf89e5816210bc21a863b0c6e1e9c03289e51f4a3f3c7da80cd03b628dc1fd8fc8946f01947d28587045210640318f81016210bc1f584350c3a02f405d80570046009404083230672175c7d781e903e6490c449817705ee3e321fdc3fb0c0d25061cd89050162019c4a08fbd086a10bc1cf8fbb1f82279620186069283018c030813312820e6c443806709b6119c4f289ffa2ba0e7c8b349e581620e6c21a80650c7627944a4839f146d2796030806707361e9c30a80b1086a18ec30e80bb04be14e48ad425f80ce01941cf803f21d642448928229019601b437d875f032a097a4a0c49f073612fc4a0839f073624140588435085e27944ff863b110928de87481db2245221643e888493ff0194879915d03b6100c371912a93cb221c4a8c85504f2210a39fc73f001e0e1a4a0c90500ce25048b2494980ce019487587b10c76459a4a0c0bb0a6e02c4217843500ce147449cc60722cd24de49b903d02b23d0249bc15d02a23cba492c51d120d246623a8538922f009c00c85f50be60db2489d28f07ad244619183d690df05dc43749078176008c17b49058176018435685370349240e4818e5b02b23a6a481c15d02a2396247ec22904363bc43158ed691eb200c03748ed807e01bc1a482eb0de920062f7880091c709a418d48df817614e2450c9090b62228215fc67f057e21fa46dc5fb0d8d234e21c845491a319fc15d82b2919b09541854383863e0e0a465c8b504aa2422463d0b303ba437a457c8af094212b446548af919a128c48048998176019c0318539113214da2edc0b10bb5228e0338063088212622edc5bb0bb5227e8d3870b2285226e033806300c23c3474b847b1e05221e163888700c2226c77688871136018c033849500ca45bc8b2901b21e20e8423d88cb113e19ec33f88a1920621ec0e08844913f45bc033916500c6406c23d8495017a1a7c35081f10d9a242445a870b108a0954894489b8176019c03185390a6e19f444cc4490931224e35680b1085e4834444c0b1086a17d4217488789b2132444386990176019429c90f1110e222405d85390d32019c3d3888ba2ca161c8bb4889910e1a6405d84d909a6132429c80b1004e006421a85b10b6e2344479892f06de0d0c8ad4887858e222c05d84c90a7213644448886911702f403380650cf61a742d386c90c2d222646a893d06fe2432443c06722c9221603280611d8e43740ee90b090fb076c0ec90b690f317ec43bc7a305110ace032806304fe0aca3e4c55f0b491ec603380611dd2076c89247a781621ec2279c02707f613cc1f0473f84361cfa2b9c21b0ae51d160bb8179242514b618f839d07010f6610f80c9258d0cee0d681ce86730f6430683010f4d095e19c866484a3034403b424b8102175c0d1824b0ae6071c296874504a20cec306424b849607943a892d106764d9c12b860c8497093412588e30c190e661cc87c88f871f0c0b3484f8bda213a43ac34310bb156c27048538572486a427c34109c121362f3850d095a0d0c3cd43f785be0fda41fc55f107d1a4e1f883cf0fd10fde2f88091055a0e541fb40f5850603d41464623869e0d7c01a44cf899a1e7218ac053013d00ae42e82c3006e213442786cd0056221c3498885062a15642f38083010e138410985fd051221dc32b8341068a1a7c43a84cf10f10c5601b884d109e00ac34988850bce221c44486cd0fc61ff416180b9016e0bf418a82430c451a4e4c880368c2b457c778839f22d100ae4a08037132200aa166cec721d20e7c875402b83820b0c01b884d10a600dc4c280b90c2a0b0c43e884d109e00ac0e78121016e00b4043867d00d60bf4445869311262524166860121b5224e80190fd21ee43e4300847b120d0b3604282cd21de24447f2847b208d222e043808521b2412416690fa90a72614366887f0d3e13642e1484f930a2542426c037130a21344c885c0909b02e401581cf006e2614161884d1116214c4498938909b00dc4c282c31132213405c884f0c2a18048bc4899806e261416180b90112021c44c911922da185449b85d722f1226605c8037130a0b0c30a80b90056073c4499179111318044444893838243ca43fc6cd0d3921f601b82c30f1a03ec4c888a111360224041802d0036021c042821305121b142fe8663039a22641b888a7113e0d141e8915690e70cf4237486ba016437414c9120806f00dc457483f8b5e15e23cfc6770aba471a01bc79f006e255a173c2e70af520060db84e28f3f0b0c366879e8f9719ec34e47b18c5210d22edc5b7086908d6406854683ff130446440379126048440082c310d600dc2ed82350f6207fc3e5891283ff199c05c8083010e00ac042850b027e09f416b86ab20963cac7f381ff05920f9c1688299039e41123d8c6c1058602e4057831b0c6a09ca2edc86b05861ec447e81e10bca09f416b8083010e14542ed8f5b02a6420a3d8c037124a1b4c161879f817202dc2a4c2fd062d0ba6325828f01de116a173c661051106c61e98454811f17cc363407987a246ba01bc86b05ae199c35582c30242144441f803710e621e416482af046a0f8c902887f027e080c43e844100f2020c0438085097e3ccc82781fd2085) (ReplayFast.packedGroup 6 0x15ce21185510a9a0a942b991db00c2019c75f80651d9602f405880250bfa102c13981e91cd23b6c48281d7107915ce1cd80bd016201940318061073a3b247488ead1d7a3bf40cd81710d8e228c2fc85fd08163bdc2e182731cce020420885811db2031c0eb8572854b02ec03380630cb6194415242f9880a101c1fc83eb07960c94056889b04f20be438291db0e0f018441d81428e0b0bfc12182151232018442580bd00ce018c02b802503d220d440b89230e0a3afc7448ea31d8205c4497841124d91c16032806300c2010c04987050e0e0bb43af825903ae3a94745892f82e2065a491c06500c2086c10c8ec4902f0184425806700ca018c02b8e691cb639747358e5f1cae205c0b881d70822491248cc0bd00c200940f981e9120a39740fa8e6085f30c9420283f9079602b444d82f923b524160fc82011d710be605e80bb05f2004244dc39b017a02c403380611e1a3c0c411889b073a3c4477d8913120a1b0436986cf0e1622d421889091dc2101c127821510c1244e0138019080611a41b5490580c2019c7818f0d073a3bec78881a5073602c4478c6070d8e101421840ad87960c9403080ad0a9e23c247ec04511e707e400a48f1824e3bb246fc0bd016209da46cc6c710770194030802725420026004814e904f209c46c834111e10bce28382f2815b0f2c192883b0159228e058863107fa10c241dc39f00ce153c41d40ad8796153c056483b824e4592056c39b0aa6155426680ac904345f43889134815b001405880ad2322456c34c86070d8e169e21885f90b9102b6002802700320dbc056836a879709e4494433990261edc22e432580c2019c1928fd300c60c9c13c832514ba01840338e7b00ca3e9c1cd80b1086a18ec1d58fb6864b01840918279073602c40328325073e0e8419c8fdf1f9a3eac7f0854f086a10bc44483eb07f2100c7ed89131246161c2d38fe286730c941cf839b0672018409189e48757076c423433987360c941cf83a1067201947ee8fa91f963e7406583cb07d60fe41d58fd91f221044191890709ba0f5c3d2925d15663e821e5c027003213341b543ab880e054c78e433980c2018c193c54f02590c960308e8306720c9c1cd8324864f018c03084c302590c9623a80610c1a39d214fc58704524b1c961838700260c9c19292f3053e0a5c345829310210ce60308e8100c604b42a7806111be3a0213cc39b017602c4033806500c6018402b853d04f2221c1d583391cf639cc7408e7f086a10bc1f58e7502e220ec26d85350a461374221847107f2101c73e8e550102104419183cb07ae031c31d87a7014239e441087149077018429e839b08ea3a0c306c06300c239cc0b880b1086a019473b80671cf6015c31d87a71cf23a1441080cf0832161c0058387001e004c3fc400b8f264b0c8f592c70016040a1e5c0611d050ce61d5853d04f2019c03083391dd2049c78043ab8a7a221c13c80bb00ce01940318061093e12cc25684a7146e23dc485893b092a228c29b86850f3a223419c8ecb0382215219cc887125e09e41cd89050162018430684351dde181c19c850323f50ce6443827915ca183403080b1073610d4777863b1dae033c0328ec70f4e3bc42c3841911fa018c74781711dda02ec02b833909d61fa441d83cb07560c7c96392c312320e1a306c12711e609e40308ec28673221c13c8ae511e60e6c058806500c6018402b8ec71d1e10d40b8861d09d63bbc41d87a70c7623f47788ed70832161c067933106720c042d5860d12622c062ad85e109bd23ce13c888711e624bc572c0611d52049c75948f384f223cc0308eef110e049c1618ae512812bbe32f865309312b9603084b31e1d23ce1cd80b104f210d43d3863b11e6049c419c06500c601847638e8f1de23b5c0cd81710832161c0eb80cf106615ca4a8c5230c0d23ce058839b04f210d431d888711e6254425984ad11ed254603280611d9e3b7c0eb895094b70f2c40d4941832a2302479c39b016210bc29184350c6e241444486c6913317242e3855f0af918ce05e80b10c6617242fd827284f3250413c812711320e6c47983a114b613ac40d83db0a8a140c4828ab18c0e2ac256dc55909c12ac6058843494b70e6c058843511e60e8444c888700ca215452d81d903ba18ec8714a5ba16a076c31d90bc91e709e444388f3125f12cc25680fb11ed23ce44c839b120a221c058806700ca441c21a863b14b644ea44cc2791282221c4798127125e226451bc4b3095a129c48588f70d02228a497c39b01620e7c1d0918f234e10bc1f583f91226469244cc0bb00ce466c29c8681113123ce13c894111e60e6c44380bb0162019c011919f085e24bc25984ad074623dc8c3846107f214dc0a38738925f019c093919c91e709e44a0839f074223cc093918e91e70e84443839b128209e409380b1085e100c444843500ca443c48283390b0e169c8d44339927613ac40d83db0a22151213cc39b110e02c40328a3715620e7c1d08fab1fc23f3421a842f11120fe4201861d07d63f6c208832312262b6c7f182290b0e0ce449d85cb0ba609e427588f310260d843f184e1125d2b6e48285a695af015c0b8929292270c8c20880bb0b0214e429b847509ba244c1c34ab1946e29760338fd48b4f18b436345a38b4e194c2d14a378736241444380b1146e10d42178a5d093e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18408280ad0672166c03080b1086a3bbc3d3863b1d7620cc75443398092105c1cd802700320f2c1b5840707f209e40308105015a02c4032806300ae0ce48b6901d21e63da4040817f0902031423184350b06000c895458380ca43cc031901d004e00641b583f922da015c31791790452002c43843398736009c00c83cb06de09e40308105067a02b424f8463016210d42ed863b110a210c42a884709d6143419c4463880a166a1e5c0ad08ce0c46031806102550c0e181852a84f30e6c05680270032118c201836a815b0e6c0588027003202b413c83110796100c1b5851f085d0f2e033806107963ba41d1915487970e841ce8ee6862309e4056839b00ce01847df8eeb22c6244c1cf915884f302b413c851f11f201242928823015a140c13c85190a42147c1cd802700320dac18882c705720f2c03280610872115c1e9881b0aa2239442a833f1df244040ec90ca8aa319c434543cb91d623fc485887b11ba10ec347833f0dde1152188c2c7113623ac258890a84f302b41cd80b1085e1b0c44989070812148c201850300921494411806300c20b1c161831104f20f2c2408e95073e408a1e5c90111d6242c45a875b06fb06542a54311873622bc44d88ea84f3019c8538f7702a64192056c0ad00920e6c058806300ae0c440028279073e0e841e58551201e408c81880cd03b6181c7fe84311fea00f41f5840702ea0df47914551809209e424085250e050f2e292882300ca018c8038481121909e602485251046019c032806304f2441c1e5900484f301240568311000a0e6c058806700c6015c13c9029201a0e8c06681db04364084816860708623fec7f983f9007a05d4813806d10da1bca13cc049015a1494411806704f244ec1e5c479121909e610d831103b60334024817f015a160c13c85251046497c37382910796019c8bf8557017a02ec36982fa84f30e6c13c83ab8162227c21a4003819a076c10d84250ff21bcc001806c84f3149441183ab00ca018c13c9145221e1cac81842798a4a208c1d5839b016210bc21a861d00ce01940318057227640a48838279019a05fc0ed821b07f2101c8c98f770102104c9218201219d0eae03383a1075624042a8854121550eae1d0806700ca018c23c84a7201a0eac802455180ce019448085510a8241e22c1c31100ce02b4024852510460194031858322c6406487791270e5712040ed88448b07019c02485251046019403183a1202e43ac3d883cb88f22112188c06300c204cc02485251046019403085830e560f2c23b8311120215442a08ea48797019c031806107951cae1cd80611e1e01840c78ab08b070124292806700c601842c18f011d2a1204381c8231219160e02480ad0a4a160c36785568b071494411839b017a02c4033806300c20094218870302963b6c74984790b061b1c2fe840b10c207a44828e688e07149441184771219160e36988cb108915461cd80b1086a240430e84b312160b04450453f80c6018409643cb9d263abc23c854112010c4603084771202150475b40ad80c601840998049015a0c4441d8325817a02c4371827684f3461c1d1919c815b20ec292839b0d8e155c444404987360c941e580ad009209e41cf83a10b0614fc1cd839f0742160c2a88005122e02f4058918f0c7623cc21845838e0615348c6453f809209e41e580ad0aa20e841cf8005073602f4058806500c6015c01286c7080a408c8c791010e56181c45180cd0436427c218918b02e20fac2fe840b082207a47b988f1223909e605680670b06467402480ad00ce160c85380cb00ca441c13c853f1566433a29fc06300ce40a485381710196019488380bd01761be4176819705fe1c2c89d853f060a0a4417d917e8b0701241d183cb064a02b440b854d0aa200141cd80670b06461c48bc6c7080b02c420289170861160e02483cb064a02b440b854d113e160a167c685059d227e00286068b0701241d183cb064a02b440b854d0aa2001413c839b017a02c40338431113e42742c1872d11e7477c139458380ce018c81081710196019487f80b10862001429f81db05220a648bd858305fe065c3638733081649743058f708b07019c03290ff043602c421883eb000a02f405d8057004a160c8c486c7114617f4205918303d23dc420a911b11e300e4479489f81620e6c21883cb064a02b402488170a9a15442028834913712ac25188f6907b0804273935900d920d600286c6902f1544002839b0162019c8cd83a3230a467c48988f08aa302f403386d3102e20d42a8913d0e16467a41ac6d3017a0e842a8889e902f1b3c1cd80b100ca018c02b80cd102e0e7c1d0883503b615448c6902f0862435485783eb080e00f40b8837d1ef520d62a8910c902f019c03287050aa24422382c1db10b1071617d829103891c0e013801908d20a96290836a80930f2c19280ad1136012438180b1073610c438282a5073602c4218891723b51c16382806700c23c141ce8efc8e0b153415286068e0702c41cd8431054a153403086071e1d15ce00c809f05f317dc363404987960c94056889b05f201221bec21b0336080400a809306fa1c0c97481c68093108c1f585510a9a0a941cd80bd0162019c031806100ae00942b98f011d2a3acc7618ef902e2012478786c7114617f42058f0904e607a473684111dbe248c06389050029) (ReplayFast.packedGroup 6 0x19c0318e9300060054757817101be040c38f875f0e320e6c03080671d5e02c421784350c3a096c02080471cd2101c77a425b80c2019c0318e9301be0194765805702ba39a42038ef507fe096c77f8ed50642097a12dc0b10032025c0f9806500ce0184765820b1d7e3b6c0eb821b019e096a12fc07f0346005a056c06100c6127c077812c808b009c00c851f05490056056800300c2019c03180451d5e03bc12f812d000601840338ee9073602f424f869907520e4c40c84eb1296005415e88550e16230412a8eda802b0184033854f1e061a642aa80b1086214840318e9302e20194765814b111a0a6477987111db6033c1fe86c71cd2010400a425f800601840338045029603bc200853e808b11d4030806700c63a4c774814b073602c40228f01085e10d4056869912a2136a056c06100ce3c12024c65f08e1011623c84a70956221c493400380ce018402480ad0006011412f8279024e39ea13cc39b04f2018431c427980c601840938e731cea1204306425f808a02c41cd8435000609e4024806700ca018c0308057003204147748ec71d1e3b9c20b8eef02fe120418f87a70c76185476b8587070e1e5c2b98e650c06181a022c003015a01240338061008a0c3475780611d6e1a642aa85010aa60e6c12f457380f6086c0648714861b011400180611d510116186800304f202b4024839b00ce01840ba8045020a3ba477384171dde0c7c2a985730bb60ff473245db80c2015c011807b018e1c541138ee502a620bc74e457380c2019c77480631d1e120420b80bd0f2e0e1c2c085870b7e3bc2022c30d000609e405680490736019c03085530bb63c1403380611dea15cc7348045018e052c0ba85550c0e0054363457380c2019c0a583fd8aaa15cc3634015817a02c4033806100ae009421883eb0bfa0ff40f48eff1daa104c110801503f209cc76d45738d8202c420585730861176e05680030aa61a5c1cd80610bb63a0c26b83d88c63018402b86310e2a212c0638e628c63086c3184463882e02f40308797070e16042c384630c323c4a373c39b016210c42f9839b104d1a5e05680490b36140629280bb00ce018c03080270046196c32886ad02724a84913849d0902140447f4639824e3a0a318c2211da516fe314861888c702c435e86c50c0e10c42fc85be884b0e6c031806102723a642a985550d32097a186c003015a0e6c03280611d8e3b442a985550d32048e0308065027a097a001c0ad00ce0194001812321d6049c7d3425f87b21b1a091c0ad08c6048c2aa85531069048e00180ad0246097c03381271f35097e00180672121048e058839b086a1874091803f000609e4056804900ce015c0658175061a27fc4a487a70c7601b48b4825f0de6106c114883908490c360ba80cb016210d4217806700ae049c7ea830d0f4e18ec7eb8fb70836076c03686f310da10947e8807b14bd118e00180ad0736118c2ed80671faa169e34c83d888c7048c01f800304f201241cd80bd0162019c0318057004a27fc80b8631114605fc218916121220fac2fe840b0826032c0f48f672226088400a81f904e644921ecc0b10c62169a14fc2010125048e0018279015a019c8aa81271f8d000e1ec839f0092105c13c80ad073602c4033806500c2015c231817f0902048c4ff90e9053e10d43d3863b0c2a448c2c380cd03b61cfc001429f80ca43a47068e0b090205fc20b849f00ae108c84784c309ae032c48488370e56242c14f84eb104a1892091c049073602b413c839f07b2118c03281271f4a3f3431c86990a42130c091872b1f6918e600289e51f99118e0319015024e3e021ecc39b009202b413c839f07b2118c093863888c7018c7c0848108c518e631c83d9073e09e4024839b01620194031901521d210c4395863b224518e6056839b016218ae261842e88c7105c00280b100ca018c02b8f811f4a2794218863702fe154c31d85731f6a3c6403d80028803154c30343d9873e09e4056806713fe049c7e6433986720daa13cc0ad0736009c00c827906d602c419cc4cd085d09e613c80ad024e02b41ec833882470184091863309cd0f66290806102460e6c231433980c2048c19c839b067a012403183d9090239cc4f28f8487b30184091804906720e6c19e83d913ca1002273c7130c72237a200c3d907d6105c058806500c63eac7c283f9080e10d40bf8fdb1e3e020401c80c5080221c47f1862f1f72076c10d8ad71f3d1006062808100ca3eac05e8057004a1e3c9618701258e139c11081f303d23eca1ecc061082e018c739840107f2101c0bf8e7d1caa3a0c058843500c2019473b80570f4e18ec7428e7910e24b0c1ec440180f6020472a84011cf90c0e1818714861b01940338fa70436089c1148fb71f863f5c186862b11bd176e09380ac88bf07848d843cb8dde13aa19cc0ad07360ce42a9806700c2052c2314339925202b41cd80490a4a09e40338063016210bc0938f8302fe0fe47e8841306721014201845f03960f2c25f833d093e160c48d84eb14b60e922c1c52712190f2e033806102961a5c363433980c2019c0a580b1085e049c2038f1b00f6100c20286c700ce018c7c180651f4e018473d80b1086a015c34b863d09b63edc23a800284f30e6c05680b100ce01840828279080a0ce41e5893908690f2e03081050b350ce61cd840504f2)) (q (ReplayFast.packedGroup 6 0x2c421783ff00c205740918e708203040412c80272542037c2a784cd04be0974373809684bb01841ff825d082e0574737425d80c209740ae8e6284bb037c032806102ba397c12e8e6e84bf05c403280611d923b6477d821b019e120420b87f884b30e6c0308eb70247228c01392a10162025c21783fb0869005e00a830d000a0404046800301be0194030805702463ac47668ef71dba05c418f8047019e086c053801703363b020e2c171019e1fe2091c01504f2067c186800502020234001839b016201840e28123085e2224207851d120e240a091c19f020201842a9854f0aaa133426b812302e205fc75a41238d8e0e6c05e8061004a096427a842303d2048c1ec8eb682470194030825f02463b4212fc323082201840ae86311cde12042314259873602c403084310dce181c77e41c581be0e6c0e280ad04b109760bf8481019e086c3fc4259873602c4030842f086a102412e8171064a0964067825f1dc50c96303806500c23b8c10d8ed084bb018412f8eb684b30e6c058842f07d610d419184110176018402b87f9014e11d4240928107ae137429a825f1e2107161cd80ad016210bc21a840900c2181c75b81511d41067e05e80bb26060042080c061004e020408092a1029d04060808081073602c4030819f08120ffc20586c7015a10d431b8f0a833f0e6c0588258820301f4040807b073602c4030811d1cb239ac2798e710c0e228c2cd8434814f1c649b3837b02050236002830d00060e6c0588061001a18f40468553112610bc483840912050236006883b0dc500361cd80b1086210d400685530aaa17f446c400d817a02c41394005861a09e400a8003073602c400c8005073e0034053804521460234843809b0c76139c2a98434811b0194002804520ee037c058808d0de64a2c02090a10a9e10bc21a84090c0d029e0068015073e000c01d8005061a0e6c03280a7210241dc79c81a1018a41ac1f581c520e6077441e40a7801a00541cf8005061a09e41cd80bd0162029c08090a30d3218ec3858633086a154c3894101800a0e6c20281a108061c4c19240a7801a0c3400a8003033e029c06280cd1e75029e1cd81a107f2040405341a18162009c00c8338814f00ec06f80571e76029c83641018076037c04686f302023d0c040832304ba3cda080c0df011a1bcc94581010076015c01180a702b241bc4179032833f003400a839f0e0a421a006c015073e000c186839b0162015c0cf8553085e10d4201840906f200341bb815d1ec1067e00a839f000600141868279073602c402b819f001a06844448435064e1b641cd80b1008a10d4303913686ef18ec0ae8f74864f0e6c058843500ae00340658005064e47ac37c815d15661b8c7a34327873602c421a8057001a037c05d80410ada11d40ae85391efe18ec7b141a182e2032c06f80bd004e006429e854f099a0c9c0d0836b084605741bb804102023dfc7b687111ec50dde06580bd01624a7c8f587330df2065c55982ff04ee3d1a0d0c17101be068494f8733032e057417f8f750e163d82193c53d02e2032c00280bd0162006402281a1253e47ac39986f9032e2acc17f8099084609dc85c41a1808204044109190833f00541cf800300760c341cd8327099a130c26b819f0162019400c80990846102c20388992205067e001806506ee0c342a7849f0006037c00a839b00ca015c013801906d60fac1fc838702ba346c68c8f551eae3d1420883230902010448587190e4213ac94080170f2e204c1eb81a1033e15bc272866f100d0c9e0328327075605747ac438780f602047aa437980ca0dde0ae8f50864f02c421a842f000a0194203860722050c4626e83d6801b05c406580df011a076c10d86f324ba4a2c93a856d06fe0dec00640a780f6066c0538ab306ee200a053c19b03b201ec0628ab30de64a2c93a825d02060de405381c6861b000c077853e857b0c2c2a583db0f010a961ff8098841b4a7c0814045880a02c4203842f08621b3c02286c6838b101405e80b10c761c2c218843508061d0a098c0630261025e2aa85530d8d01060bf84810205005600180670082424400a9089038a025c1064259815a10ba106c0b10032026204bc097041a019c030814b2156102427340978162006404b41c580ce24dc01180bb028d005600180670176008c00a8147126d005600180150082019c0318ff301be019483c808d0de64a2c080909b0df61d7c10d81db019a02c400c809703e6096417f806500ce41e483880bd0176071213cc00301de0c42020c04102e2018c0338175205605bc7f5800300c203bc193806300ce01840a5839b016210bc21a902d04bf24943034041802a000c1cd80bb0162019c0118041085e10d412f8279054a147417b8936854b019c030814b0c0e05747bc427981620e6c21a8889085e0ffc204806700c2052c36386070dc618b48d182290196019c02b9197227e1cec302425f81620e6c21a842f00ce01840a5800300ca05747a984090c0e442a12dc1d9217502b62a983fc808302ec011806700060054020893705ee14640ae8f6701de0e6c05684051ee20e8c7bb85a71ef102b6031806700c2052c3638555025901060338061029602c400c80990a4203bc1cd806300c20ff4096401580ce0184001839b015a3c0475780150aa60184033814b02ba0ff4734401580c2) (ReplayFast.packedGroup 6 0x486a277d20509dd24069028900922f188c2bc491385821a823fdc3850ff524263538cd6920f157c48347918be61e42393c727047a073a483c38d0e4d18de3388636920b17cc2bf47358be61cd2481c9030be2178c5144903981e1794509460d87a21832480c43b190d23fe00f803306d52216353888491e723cc2f185e5142d23ce61685f1147d0fee1e983fa91e319cc3378a9691df09343d448e398ca12cc5ed4459957e12b453e43cb8796116246ac8d516ed2376124830691ab12cc5a948cb952612c453b4615815e10d2280c8d50a02185446545db8a1a176a306c5070c19235647188dd11a9238e6248c6309562f5246ec4a509622f7246cd1e70b4523565f984a31911232e62984a717b1231e339866f158d230623888bd8cc60a3232fc5f90cbe1dd245ac65f0af922be339867114d1228e35486a71959228635486a717311b9e1e886e6913f0abc9028c8691370cac0f648939126178c2f28a209127293c2f88c4090c321842f285df14a51b9e29386e7235d211e42385e30bca177c50e488d911a178c2f28a1e911b29342f88c3e911317942ef89dc910f17cc1b9463d8bf218f2442c6a9195d21d626c91e290e30ac43bd830a90c333542f58a4e908f211c61e85f11495212e19583e0908f17a42f58a1a908b12a42598be08a77144429d48438a4e2aa22b3c6830ace19923a9c6670ea520fe19e882a907b4704345483b8be6157c2d58578906f144441b48398a22145c5b348378a2e30aa41ac5110a2e30c2419cc590a123052417c5e30bc2302a415c5e110562172416c3430fd321740d8c1b10fd120a621c8c7c904f158c2be48258a0e144c6144823887605aa410c3450f35205e0db91c2901b108c72646a38d9216f43514803895e2ae23efc5bd09b21a8a39fc73f0fd11d9e2bf857b06ca1d9a038c4c900e105ae33588bc8117022c0b543378cde13e212bc33704ad1f7625284af19011f562f087d48fb31f642f785ed14351f6652185f118651f562f285e314311ece21b845a8f63024415a83cf07e91e9e2be857b0b720daa3c7c5150a22145c604477d8a2e304a3b6c51716c116160ca85848eb7090c10747498bc22da239fc3d308b91cd62af85ab0af51c9e340859e8e3f0cc40f647198fca137a389c54723f21a2a388c4b309563212383c00311a91c163b682d28e0708b40f546e78f8a1dba372c0d900ed1b669ae868a8d2f19cc27c468d8d02124a318c6a70aba19bc40386308c7b0d6441f46398306492a31bc4a50ea518ce1ed854a8c63204c27c462d81b609da30ac4a909662f42306c43b0e82481c22a46058efa13e2301d2050fa9176e257845c8bab0f64099458986fe16222d3c34323ed166e3aa868e8ae70d942be456f90261a2a29dc1950a961ecc0b24501895a12bc2508be289eb177c2f08c6887ef145c1fb42cf897e0b3a19cc5e106710c96338832481a3020c06841a185b2068214fc043053d13ce2f0887489cf036c4164101830e0402272c6d111c512162f0882888c714343ec409b81aa026a212c07d0d5a02046c091f31afe01fc6ba935f1ae24d8c6c486590ca2109209cc6ad029a00c49349253030a0042012c025017a07ac01180bb244e4a5c03180610272044c07080670296009c3569253029e10443838065027a086c28081a50a7611d40bb801125ca175417e41ff8d9607fa128c04b04a10c3e0c3830e847308e406044258b0e16a449f44058ce21d248d74401898e12521fec1b70bde1f72003c22f03a900060038001001e1cd21fdc81b243d0f6634681348757035404e4387831a14da1bdc2d90fbd0de616c8b2886ef45b48bc85d722310ce61a28828864f0c9c19c85e90bce30ca19cc327198617b461e43278bbe178c2f08c34864b129421c8484861b147c236427997f618045ff425f81ae09da12ec3450686263a06ecc6f068a30ea068c06101a2037212dc04b078609420e2c0d10e4d0686285921c833f159c01a417d8652479a056c5910391029e46381db04b5023636482c70d39015e36782f8808b062417d40158bda1382002c00511de12a44754005895e12944804003861a018c0308005002a015c0018e87073602c4217839f008a018c2018ff0808b0e6c0318061027202c421a86071fed000e02b8005002a000c1cd808d073e029c02280ad00c6018409c80b1086a181c0ae8f24815b018c28e890708063c840a98fe8808b029c204839b073e018c0308139016210d402286072049029e1cd80b1085d0236001800500c60184046815d1cad0236002805700c2018c09c839b016210d421784090c0e3a6202bc005002a000c1cd8057073e154c2aa806300c204e436380ad080a3fc40ae8f2080af00142128278802f148c238400d8a0e10ec22a4005861a000c13c8015000a005c04680a7033e0e6c0d08403001a015a091c80d0a95015e032806100ae05747524057811601840ae8ea71d62212c10d841100ae05dc0be8e9b1d56008c417405780ae0574045807b01be018401186e505323aac4178902814f067c06f839b017601940308057008a06847358e5b1cbe0fac0408411064605c40918e63019e086c0e280a708ea12049408e6f07ae153c12cc4dd0a69048e1cd81a108060036371800c811b005c186839b0119040627b82f6811b0fe40d04017800a0c340018015011a005c12c81010736))) (q (q (ReplayFast.packedGroup 6 0x1324299485f803e00cc1b740898112217a458c439094a115a453c5f919c9225e34792032361022645f88b71162225c0f080890106021c04280911eba3ca41e8813f114d1f3e36787ce99cb148c1b08ce49aab147c2658782955f12fc07d8aae8f43118c33587a09aa71ab428c86c68b3f195c330859e8423020c0438210857709fc15d828890e3144416c86ab032a21c23b3c5f90ecd354632b82889a9f17e42bc43738bee0dca024c52306c2012414f4d4d8d4e178c28b82b09a9719c441e4d158a22145458947398062113439c8d15039535262888b76907b20f43ba4b118a1614545884b958a22142c5ca4d4781a602626a2c6a70bbe1d4a6a1c2df0a220ac2685c3450ee9082e1059260930b261401b410381be05fc08140c3818633e210dc3ff01aa10c20e3c21b038d252e06a84070e6d1d6e2ac81d08eab17844a5463f8ce61d52003cd0b000e18fa080c0e50201077e16a82e323620c1c0ef875a8f370b8c155c6ab05aa472a0d5c1cf03560a22102c2d7040908ee3cd856e835b19942d481ad04760aac0e74d4180a2027a69fc281051134f62fd89ea9a7717ec2bd4d378a460d842354779874a1e64006468588821a143bc4d2b8ce2149c8fe4d1f899a11ca195ca7706560042276c5070876156c1a2801507a213b239ec4f3096220f2165cd371a3e34aa0dcc73d059606e269cc5f90afd34de0ae8d2a9a6b05740a88f269a6719dc0e082a08de346c417186f09a63148c2394d2f8cd614541584d2da3ce008403b4d2b9e7a05447954d1f82b240e201ec03d1a3d34a616181329a4f038408141e9835e07a2692c6890b91348e26685569a3f07740364d1d8272044a68dc3ad02f9346601c806e9a2f19cc3388a7281d303a408a42d184fa0b4268ac187028d34462af85ad0af5343e198806a9a1b0ed403b4d0b847a0752088c1110265342607d828e8a0b149c2824d078dde15424a8c67d12a134165c2803501e20a2a681c0fb09a211ba15bc2b72435340616c82b099ff0adc387474d84fa144416c874d05c61c9497782d099fb1ab490648638cce145c16e886299f7105c2964cf988220c8c1c04cf781ce04021f0c0d507fe026401083e08f331edc3cc490d8d0a243267ad1530b0e4522679c13f040533c6268879c890710e424147e58fca0052389c50d095e1c4a66fc5150ea50a4e13d8292919f145442ec439119e1a2a150c27d05c60a82341c683056515ce2fe85728eeb178442e429f8bf21dd2068c18d01a10326064829e89cf0ecc2734cc38a32330a630c5fb19bd1e7e33f8c608e8b1a9c3cf416f82de1d12005c05b001530f60b88c3c90df01f443748ab8cd222aa2b2c56523cd33be12a91ca99db03ec6744ceb80aa0daa674c4cd06191d563aa84f88a8f0654288854699a733a466985e9187d33a62ef85e31885339e10a821304c207aa30bc0bf0c2d33960418089081d232e2bf857b0ac20daa22cc8cb08b1338e1f0801099bf158c2bd4be397c62f0266ed0e703b23b9266dce4d00211e9e2b187a684c7084c10a826303d508160f0820494bf297c25284b116a9330e29787c083f3050c0fc811c99570dfc64c41f583ea0c1a652c6ab0d4e2d2264ac355088a11c2644c5f10bca2c1a63dc5f10bca2daa3d3c5f30f4d2f560448bd494a714342a548d994a62362634c0b3085d258e05f926283f349344b181f90281312e05a842e9893061417b4a2398fa288c64a4bd5865600d2578cbd515e212c45894bd5895e2f52419c3e10ac220ca3d3c01f00661e9a61ec0df020530d60e08996986708dc0f54a77a5420042465c8cb096629da46ec2db11b92fa6775912703b643ba5e8cbd114a92f8e5a782e315a12f8633388629053286c4148c5694ef29c453b84af14f92f761718b4895670ca45c2498d92de25fc171898c90fb2acc75d887d21612f562598aec97a3335c0f08b4e970b0a0414180348b2f014c2cb4ae5831604ca318c6670c612ace5728ab296c34044240913e849708a41254b578a1e152a5a6c0f5051a0a0401a4b3f98620f4464f4ae583ba075c763459b85c60b542cd45839252160c48e4ad79dde44ac0ed90f291c72b9456b88e2965b1a14910445988b22a6a46ac8d516ba2e042568ba691ab235425884af16ad2b966028c79095a32fa56bc4b1095e2fd2559d0dd10fa3b5a000c05f00012ac62f4889490670cac2be4825904a20ca013c019004e01840338371078d08b6116827294bf2d4c2558b7294bb0d0c4a54a5b8876141c2774a538d021682526c55b109d292e3398ace946f0ca40df4a2387a2307a510c43b08722e122c4c6010b1128760db89d089df13bc157494992920822284ca1d0a0e14246094a1d98ae144c6134a1b887610fc62943998732321a50cc5e5148d285e2548c4a93ff1b448ff831a913f1a9c284889e93cb1a04332819f8aca067a40bc673102d0d461a88470902f156c2f0881693bb12a42578a228e7f0cf42394339868a1cfc19c490192021f824c7c5ef0bc228a2276c4ed0fc113160448e4e83e319f426281f092a31314350494b8d4e1f9442e494987ca1faa2c5c55d0cee18040e0858a927f0f441f8493981de11723ecc4ad10591f563ea87d88fd30d143f4493781de127c22b4931847a0cea493c25513ed24962f9857a92471edc22b80ef0519246e3478ac08b9b093c2e649198576) (ReplayFast.packedGroup 6 0x93c4c54dc58a321b2c6e0c52f0aad08861c88393072e13f41d381d90b19079620687368347068c11081e49b7f16ec4a84239810e08e26dec1850e4536ee05984349b73149c5f24db784ba457224bc449092d1df628a877c92c70b7c4f4470d817e02cc0c4870d12c503ae39180eb0176147439c8b8480db00ec065806c9b6b01fc10c92c6948b24449478cf88aff17ec2dc857f18c2188a26fc2db0bde09240db84de8f331e6461b85f114891e662f785ed143d0e6621f813f07310e9625191f70f320e926d9c5e9055d197e32f8d369b5f13441ab4d85827e369252dc6690bce1a4a374c2e30dd234ca3aecda50dd71bac69947558cd21d520d0c43b027e1aac52d875d0a820682342c4411b0a12fc34280f3065211aa638c4af05e527ae2d789ea982331c42f18c109b5b0b8c31f4da98bd2179c61c491798c2245a305c0c50c15161628885849b4f33644e882551781024e06380929b4b0b8c1684da38a2231926a4c5151a91363e60785df182134ae62d85e118bd089e2f385df1989088e113822321ad349e32b84989a33195c32e8663035d34063b881cc81d703ac0a64aa98ce62aa207cc67915a103ce07980f9006920862f6882081571a04055410782e2041a39cc3df0e7108162f28204922310444884b3f89a22cfa378c0db0de103f607e88bc99f717f467e43518a460d420fcd27303f120b60628d188d0b12fc34247e988ee33ea3c4c4bb0f1118de335863684c717dc13147d98bc220b22b3c5e10fd114ee28687d886730b7429d424b8a260ce202ec05d04950a16142856699df0ca41998470992f13dc6c7417782ee349a308c1810c2106fe32986610cb206fa162c6cd05891e0e19492848477143c1a284af047512f607d8d8486db13443c142bd832a0af20fbc4bd06da07da610c4d324292f5e15792ef05a12cfe07c835d08dd2ace13d880694bb19ac3ae44ef8a1604fc2774939867a24e2410c5131041220e13e888294030b74677499b85ba0aa243ac1c1221508062da88748373334466c860119ad010e0eb819b0402010c0dc420985be024428b91bd0411264e334866b17ad24b6364889e8fdb08c413980b30fd90b1616284ff8512195c34f439987a20e6427f491d827e0b421b6c4410eee11ac02a836d0652046424c491b85c20b42474c6ab04fa201a473c2c1113f1324464481f8952154214ec5590cea0a72407c5e114b91f6e16f82dd14011ebe16f82d913e51eae0338ab28ee3051c0a6818703951b9e20a880e84bb0974373899a8dff1c5c8f346e78dfe097419f899284bb097437f46938d563402301c2e316bd1196209881e880b0aa432484e087e717b42f18cc487e31d5c6c041a185b21dc40d0439581ca0bda0b0c0510131048e091816109a612fc64c41618246148c0b084d3188d06fe38b81be82c30584091851b0a3e140c24f839509a61b9c659439589a632fa0b0c12309a6335a091c1230a3632bc28f8cbd0a06127c25f8d2b192d048e091851f0a36148c59f888502c2140c614849f097e34ac61041618a36140c24f85e307a212fc63f86710ea60b64598415584f60a32091c51f0a36148c09181550bc62214281849f02c22fd425d8c8b0ce21d4c28f82d91671058628d8123093e13445f784bf080a2f920aac4d1179d048e28d888508ca148c09188e711d205542f08d831871055629184650a06127c0aa875305b22c320aac49f0ce62a3c5f082dd056e2dc2091c51b110a1194281849f02aa048c0b08ca30a3624744908d8282ab178c0aa41618bc61a4a0aac51f125a24a4281815507e20d046c18cb682ab199c3d78395102a0ab416e8ba9056e246a091c51b110a140c24f85e30cce05541f981230c8e1a2c3a9881b02c218ca091c5e30c06048c0a9889e8c0705840ad854b0c06321a0aac5e30cce1ebc3d58395102a48143ed82ad0d16152c0aa8647190d1a4e1a0855b0d26213a6c1c6c51b061e8e3d1828c94ef2e1453b86648157131c0554da1895e1d4a4a4c9491b423a9c0ec90729b4307740eb8ea4929341b475181db20d5137e4a484de9b3f1aac16c87529b3b17d436791b89b3716ec6a886a090bb19e4252885c9b332e141464d97868a00526cac6492385364e32386430a2a1d726c8c673156e2cb615c870e84ff09fc15c8b2c8f930e343e44d8f830e14d26c5c5f70bfa10c26c4c0db0869361e2208d369b0b12fc3bb4d8386aa0d9c2348b4c8f630b7c2f887b086af0d5c6984d818bf615f26bfc439068a144c22a4d7d81fa0a326bdc5150a22318a52dc6a90cd6296a407c321101d35e625484af16e535de2188d77086a17f43a143dd87ba272a056c329015935de21885210869202e20a880a9aeb032c0374d7380160e02378c62f086907ae16a86f0835f06bc0f5403d819a00f26b8c47719f614ac17887929adf062408a424b882a092a44dc3f9113502b61d780ac9adb054482b4bb5973e12bc5bc4b43895e28f24d9c4af13b10b2e16589b2958f2ed45a182e3158d35ae5618baf05c62cf26b4ca0b1acf278417189f49acb15642c64cc197062ea42578bc081bb03746604d6382e211ec083495d818a2572405c22510150af616e8511057935863fc800b1abf004c1c04d5da18a43cc0ec8eee9ab72a7458f82e3170535665948aa905c62e4a6abc2dd16bd33963558afa917f19fc91748b789ae)) (q (ReplayFast.packedGroup 6 0x33943ac88130ed20ac413b85e70ee62bdc48e8bea8ee729ec52c868314b509de3018b5915e629e45f3827d04ed1d9e4c98ce517b22fdc6008a7d15f22fb428a85e711051d6627c867314fd04b67e2815d02a23dbc83082510dc204b22aac5210aaa477a38bc5150a162f4a301c71714ca1c5c3018ad28e2f2bec1718a7e8e0b078438241d18cd207422b8c7170ae11c161e8843f027e1c1427847578a2222523a2c7c309e11cae09f8c868e27142c28b8bc68e0f03ec429469181f6486a342cd5715e62d645f88a7905c6065426f46838a1629d2332c1371b49137e5fb8b590c7e29e2069c67111290276069809c8473024426f4001800208e2319c0010cc9113e000844e8c4b000434240f3800203ca2bfc0010afd188e00089168c0b00046cc43f180020fc20cfc001033d176e00089e48b7300046c145a5800229da2c4c0012519160e00087588ad700043ab4551800234122a4c00117a915160008b848a7f00045a64535800227fa238c0010ecd111e000862287f7000440443ef80021a42060c001018100d60008034878f0004223430b85ba0b7c4fb423b82d6191c3a941b18bfa1f4200ac513068a08ec32286470362005215cc8210add08161028b00856f485c49b8918856723a42b5800c853319cc44a427785aa204c3b489c6846b0ff40db8249040b08143f541f584fa1d120f3d2ef1b65064e04f831500a211c205ec0fb08e102ee25f879c804700fc06588f48003008c383800109b20b12058c55d0b11023e2fd82e680e70b0c3b940678bf201ca011c02310b101968b190ef0b0e45ca031c6631a4d018628c808e8047008c383402784fa0b644e34023804e24a400082c30b4a02c424f8023056e0acc34180ef12a6243447c893d07f6118a011c0bb00020b0c01186c3017a1522011c0010586018401380670176019401185390512051c33181e70b0643c40ec90c280c30004031806103260b0c09541938162049c03083bf1ddd02c6000806300c234a2033c00105863752012c0250519009e2a882c300010096331830c8033146c3ca400f8d9e023a002c2db05c607d48d84001800a0ae4383800111f2018c03084d10e25000e45e8ce88003223c00c8027046a0f1c1f788c30ce60b7400086050615000625789290ce613e405e80b104ee230c0c8819305ba000c012806700ca018c4098819103a1bb41f4830705ca00046e18fff21be34bc00785dd082e476c872400180ce018c03082991d1a40347fc800103b21064312885087df230c16e8673017a02c403280630d1e1b6440e819507d224a418384d504ee438c14c900e878f08d40138019111e0f1c0308063094a1a3c40987b71252118c077812d0a1a206c1ed88df077e24a4033806316c215121e3c027111e129411a801909aa237c05e80bb00ca018c871900f05320bec89642358032216446182551299009e395895280331cac4a9888f0032009c11a84af085224a211ac51507de1a3c40987b7046a16cc20f88e0846b019c030853f12720f1a013c019111e009c11a83ef9186145424f84d50d1e24a440d81950c6508d646180650852107c4948841095e065442440278e56006420f88e48033230c16e845107d610a4494866b111e001400c83ef058e009c49d84af0469009e2d98735004d0fbe24f84d912a608d634788131a9a251a00cc5130cd6223c00282c70b72127c26a84c7024e24a400c88c30a260654468868e803324a400c80b107d6026405d806700ca018c485894110aa07047f68d8d20f23ce47ca8481046a056483f83ef206a14d427b907a8b730014163867707d61144033806500c601842148929025a03bc2dc83c7004e249419e8aef0bb6242c4a08855094221260e0907c8bb712bc45c85da8b7310a4494806500c216e431d8dd712922154424823b8bda08ea40fc4a51a0e1f9628a89308e570b1c002471381f604b2200c5ed0ab21f92098c2d51b49001620088c30e2604c4494886b10f623ac0028671103e206c1ed81950e56151a43dcdd50e0d21ae2d287068263100447c870709aa04c2389c4010e0e21ac47b85a589a204c607d8130880321ac4a9840112521c1c2a8c06300c213540994401918606542a884af0e0e1004159866d0e561c4a2a8c4af11861c1c2a88dd70802169443d868b103a0fa444e82d5134b0b8c184472b9186019c032806300c23fbc84890751d520b7439586d8880312bc286806700c6131c20081310a4a03bc4d24dd7832a230a6eac06300c2131c0994551895e143403180610aa210e440987b708ae03bc09548d18c66206a435c8d110d5374e6e990c090d71c1c05e8dd50b7a02c413b88c30176019403182fb129a223c42c825510d5375638389510176018426c85d49ba7161c86346218bbe1882498c4a511a5133e07d84ce81db110c07645a58ce219cc43d459f8cc2195c32e86630b4a24c42cf413180c204c211bc2371a31374607d878c9ae70b7c4e942218ab20882610c67f18411886300862093bb277451784a514493586026807687cb136c2809170840b0f9410246dd8dba0042007cd61001e35ca6e7c07b01023cc25dfc249177d37361c2858c9b97092412a8a509b9319a43358c6a955319c45544b75887e2dd24e6c477202d068616c81a08ccb1ab4332844f889e113401a49ab894a12bc4d5498b85860c4a127c9cd12c2) (q (ReplayFast.packedGroup 6 0x21ce0aa88728e931a9c1588d4d0e9121ce2ad86a70fc6201c3ba843710e522ce1a98544913317e444c8d388c470a042238d808aff17ec459856b0afe188c5bf89810b5e162c5bd4b6385262e0a410cb6310422dca03ccb69173e2e2403c8b9698031d545614ba58b162e2a02bc6ad0a32015a46ec8dd1451257e4af8005800a25e246ec8dd05c62c62393c54505111c0e2d78726842b084c381821492b72e948db8bd8853f1a9c3338987053e256a1aac3550a892fde2ae81c117e30dfc2c64beb8bee1b1c17a8d6b1c112f9e0ed912084d717dc05a826b17b73464107475d8eba04c25ecc51117c1281e2f285df140d266e2ef899a93f317942f189f8975b22546a285e5140d2db62ef85e316d90a5e21c8673052d2e1e21b83ca96ef178c54549d78d4e24e415888e18bca178c4eb432596ee2a5a14bc55d0c620dfc2c6829706491436333881110261a9c5bf8ba50a1a0a4c5d648a793fa2e1c14fc5e51a85012614f88a7009103ce64489f0809303cc024475d82a2166a07ac0f507e236043308d7c825b1a2409646af85aa1d7200ac4af002913062608dc481f319c407c46438c861aba238c8e108e1241e2d789068e73147439c48e18ac223825eac07d1b9d2f4e3338dc886a311141a844ef8d5613ba202c669080907de33e81f68f63145c3d846418c82364a5e7c50d1b410a76334829c8d5f1abc6ca4bcb882e35c25e3c4ab1a95159e28985668a77178429d4b85932216e21f8c99107e102c633a80b092c70b644b14b7985ba2b625bbc2df13f90a4e2ad829295bb0b6456e4ad985b22b62149c4390526248a5bac2df13f52d8616e82df13f12d6616e82df14092d3656a82b906f52b5616e82d915a92cce16e82d915c52c062fb87ce95ef07b40724af38ea60a645504adf95be2f942528bda92ef1ab44bb84490bb52bbe28a8c6c95bf12ac2588c5495a732f42868c74957714445cf4aad8a162ab255cc50b172d2a8e6978c74952f34bc5b94a7996ea2dca53bc50b0a2e3092532c5110a2e30b252ccaa91129256616c82df12b1295e16c82df13dd28b616c82dd15bd289e5c488b116f1285e16e8ba49407144459948598a2e30e236cc51310b1109e63a8b1f1706117c516408b8d161b644098243084e022c10a43f58266280c6b7415b82b60fd2507c8df095e32ec2f18c2e941b145428b8c0e8f93144455c4727871a31842af87270f91280e09a80e3026527fe07d828c918715fc3c8880981e20a323b9c5150ee51f7640488c318b915be3ee856e925319bc49447918cc20a0414184470f21279616e82df1405278e55d84af152d1cae21d872a8f830b7c4fa471f88921f040e586e10e3e12524e9c7bd0515271e1ae834d0a8902ae08780aa93571c3418b818d0939268656084af1539264e0c681890929263e4c782db05aa274a4c7ca5705ae27524a9c5110a2e2a1a4a6c5150a2e30523b6c5150ed9252628a85111525183609f860c8c23106c308494781f633c24a0c5e5198924f607b85449277263c51385e518cd24e628a8517150122e628a88b88f931a043e449378a22145462d410b8b3e042c2ed4931832a4d3a494c6710ce62a8a48ecbb10bca280a48dc51f0979246648c8a0d0bc6283a48cc5e50be22f2a48bc517179d1b6e2fe86da921b145c2858a849217185c17e48f985be0b744ad48f784fa1c1247ac1e1112d23ae093831691cb1aac35389f091c30d4c6a748df9b1e17a460848d18d561a9c57148c3894a320a227c44f039522f63538cd49173145c4cc489d8bf60852079c56101e5223e35389ca9107036c139487b816a10ca2b2c9ab0ac921ae21586de90b312bc2528c1890ab2c3c2548b1290a335e45c384a516ed212647984af1205158e2938cb881e7158c0794841897e361a404c4a9095e31323e1c2dd0f2b0b6416f89e28ee7145c6054759825e04cc02686e481cb110c28d8d0101ca0732342c00903f1168e16e8d4c8b430cf4469456f942e316a2b2c9a10952268a29ac523088a0f1c079836308e5137e2d185650b4108262f8820885a31a9c66242b385ba34ba13bcc05025b29fc09684df130a2bec3ca8dd117f219cc368866717b6145413b88e30d16367c40985dd0bda1edc5e78cfd17de10ec159427797b62fe416884a517ca108c1b48bcf068a09dc03982c30a6a061482a42d185a20b8403942d197b619cc168856e892f14bc24b42d18ed21edc168813f04ee2fbc5f286ad1afe36745e744df825a180c53f8d570cce33945fc8b5f09be2fd42c285e117fd137e3398ce508462f3c2f68517112909de09b813f19862fba096cc0504ee374453f8afb0ee6180c342849f025a1f0c4098758825b180c17a827709be03ec2e4812c8d0b180c53f867315f61dcc13b868b10261da416886850f871da41688c0316be296c3b3c1570c7d1a1634284cf0ecd1dce13b8afb05aa37445af46658da60c6a13bcc050f2a09dc3e1849f15f62f6c47184a50a3219943b98be48f8733945fc8a7f18062f6c33985e719bd199653f8bdb16be238c252875917ca204c66187690cc91dce3698dc084ef30143ca82770ee62bec38b899319ca2fe453f8c0317de238c2f3813f055e4bbc48d80728ee729fc33989930ee62fe23cac2d915f51dce6728c0317b62fbc34585e70a0e4d0a3b3c13f17cd09de3018d570ece1c5c6ab86031326) (ReplayFast.packedGroup 6 0x1a9c1af832706f90d7e33984f910261da43538057052628b414c85e306be308c09f81308abf178461c435f8bc2178c5814297842219cc03c84f910261da414b86310b9e1f0c1af8d150262055c2cd435f8ce613e440986a7112a17941af88210bca28bc2af89ec904306542cd89f48abf10e42af435f93d20d7c51245cf8bf219cc27c881d07d220641cb88130f6e1da40ef8d150b9e35143edc7db0b422ca23edcb1b161e143439a8aed12e62fdc58b46318c621f6c35b86b3126e14543538bd91346205c51247db8ce61a9c3ed82dd143222523edc6a70bc2152a318c5fd0c6219cc27c881d07d2204c3b4879583be3452318c67309f2204c3538293145a2254318879516460d7c640479588722cf42afc6730cce157a318cb1506be34aa149c67309f2204440986a70cce178414c837b05262de22bfc6a709ea152e16e8298852f084403c86a70ce6152c3c782970f8615fc44a42978f1e19cc27c881d07d220443df8819072e204c3db87690d4e17ec0ef85cf112a35142f18aff15fa2c24286873515d60a5c58245cf86f62de42d0c7db11a515fe33984f91026199c2f285e3120628544f384390abf225c2e788e88a97084403c854b0f1e1a9c16e835b0531152e108878f0ce601e435384a98bc20df2108c211000703ec001437d85ba2252108c21100920df2237cc9511820d9c29f437d80f219cc27c821106c203ec07a881b07b61a9c41a8363912a0df4479436181f611ba14fc29f0bca28f44f7835f832a166a108c07901f60d7c16e834f0422286403c80fb06be0b741a78211053f1a9c14c8a030d4e199c47a82e30b0a28f2108c0fb0a4636bc16e834f06a219cc27c836101f60d44291881d07d235ac183824304220a7a1b0c615053f0a7c460435f81f601e416e86730d4e0d3c41b889506b7178c61c434f8d4e19cc2f0883d05320cf428188c0864b1a9c4a682988617127c186835b06150c3633984f91026199c6a6430b861612cc2558c1886172f142548bc882c7178c431415b981a2f0c603815b0aba2fc20adcc0d038226620aac155190212cc5ef415589562fe2044cc2b0952306a03cc67300f2056c0aa80890d4e13e44098163140e2e0c3ca8d2e82c7058c52f867309f217ec185855f0afa0cf45c18515103e2e3c5bc8d44861720641cb88210619058e33984f910320e5c40987b70d4e13541a78a07064a0c2c31e85af0eda0eac44a8b75094a22c40b18f7c8617281c353830b1a5e46d447c858b13c90d3e2fd89eb061614542bf830d971e2e944c140fd932221e4144834f06be1512044c4cd099e147c07d80f5061a325423980fd06c2022429f430b96fe2dec2c5898082ab19cc2d0807902b610a452f868b1026055441d833d17062e4c3db87e482ab19cc52f868b10261a9c0aa830b13fa1794192430b8ce61a2c40887bf10320e5c353854b0a2a0d8c3a9830b052e27921b1c5e5123a0a5c4fb41558ce6297c34588130f6e015c1b1882116e62e2c28a84570c6203bc0aa482190320e5c40987b70ce6152c28a88078fca1f6e458833d01de196e4328d808b43056c2f98079099a13ce07d830d0cb61f3a21ec55b0d4e201c13d828882b72ebc339815b087a04b439e8b82887b19cc2ad85e109f2204c0ad86a70cce13cc146827b100e10f456c8a9689e72e4c339807902b603bc20e84f910261edc3b688b1170510f621c8b8286c7288453c415b80f2133407d851f08da11cc2678673067a111421b80fb0cce13e4415881311762ae45cb815b053f0d8c302415b8f8a10f45b487490bc60f440ad8c8680f301e48d686a70ce6199c3458813103220441cb87bf053e13cc6a485a1114e1f0c44a85e5140e27ec4fb881f052e0cf441d891c8b4316845c947a3867a0fc22d0c29f0ce601e48d684f31a921a9c34487a30b4222546a28b6d16fe207c19e88988b4335248d6868b10261edc3ed828d0cc20dec2d08d808fb735248d6868b10261edc07788b106f51e8e14f85fb0ce601e48d6868b102613cc6a48819072e1edc39a854b103e22c4311c33d01de1e8a2a5cb5316f62fdc4c044f381f6152c27986a708de2bca2a5cb9510720d8400c44f381ea01244fc446f8f8603d65c2899101ea0a3464a83670a890a7e3398079235a0a7c34588130fc611bc5aa8b8909e62dca237c29f00f219cc8d68baf1a922d8a14fc67300f203ec2a591ad053e11ba2a5cb9500320cf44158aba88df1a9c6058af2853f03ec516868b10261f8c415833d1182148c6ab8a4d15a901e603c86a70ce6199c27c881310320e5c23788510a960a7c5c788a70bf6260c4f58ba4853f352433984f910360f6c40c839710261edc353857f175a1edc6a4857f236a2dd43ed8463053e162c4f2863d16c2057c5ab457f932215fc14686610506188a2bfc0ef01ee03c4458857e8a97352433986a70a1a152c3e188948a97107c4fc450d9322230a237c07906db03ec268835b86b60db423786c5116901e64108b930ce601e44288d4909f2206c1ed88130f6e14346a28c0f173e289c0af854a981f35243398b6389f2204440986a70cce2d8a410c6a70ce6199c27c881300f2352441082b1181717845d748218ce601e442884f91026302c5c4841f1041302e3398079175e3524428867309f2204c40886a70cce0a4c1bd407989f2204c3e2866701f613444a38daf00f2))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc0ad84f9103a0fa440987b70ed20c94286829703be108c5788d1506150c9642085f510790c366ad83088427021c0418212853f0944763415f82b6022403c86a70ce6057c21187c3155e0c3444a85e10bca24ec5a1829e861b19cc27c88130ed2345417187670261057e044842300f202240ad85f50ce613e440e83e910261da45578795061a057c35a85e11ad618fc0ca8cb682bf19cc27c88130ed220741f485f5155e1e543538299145a1cf40af430d8d4e0dec44a85e118d9056e0448079155e056c1868a070f861a9c33988950a2a2e0a186c67300f20224557815b084635243e186a7112a1794505415b80f2022455786730d12056c4c8829701de03dc07884710ad60fc419e83530a8a0d6418684230a42171c17a84f90d0225dc40985a50f6e10dc5c183cb08b612c438b430d8ce61a246a488d50d16204c3db830b17050a5e2fe828d052e19844bd430b81de03dc07887a308b90a5e4c8828d0c0a19842b9400d85e6188c00642118e46274a0adc0790112056c5d78673155e0d7c5c1415b80f20224557815b17062ebc3398689155e352436a8cfb173a10ec660821082b701e40ad80888423199c34582111025056e0ad8baf0ce613e440986670e7a1a9c5578d490bc2057c15842118ab61a9c559892282bf107c6ab415b955e2e0a044c08900f2246c0ad84c305261f0c41286a711260a620adc67302b613e4409876900f208442fd881d07d2077c044891b0cce0b7414b815f16190a5e6a68c148423056c03c80890d4e0844193854b12362532108c15b0d4e084428a82dd0532057c2af421180f2022402b891b0d4e20bc1bd88250531056e108876d052e1a9c0ad8298852f0b6457442938a3214bc38f42118112246c03c408980f21a9c04482110f860a4c424878f05310a4e14984b311e60a6428184bc852703ec25e850305321f543c489188423022403c86a704220a4c3c782990bc2177c2f18a0f052e30ac604850d09622f2214bc5e3096612bc5e1850d105d0a4e24f80fb01ea12f43c28503061a0cf43aa8c388423022403c82dd0d1219cc10888d509f2204c40c87e3072e0a4c2578b671a16261c5da850d0e06285c2c58ba0852719cc1bd8211893e03ec3c2833d01ea20ac5d7408980f21a9c339808904221f0c149878f11261d4a149c68f10360f6c3538673097a140c1b1421181121a9c339821101ea1e3c16e87530bc61a3c40987690bf620741f481df16190846353867304220a4c3c787530bc20d6a149c0fb069e0c3461c421185ba02220afc6a70bc6144c14c40898d4e19cc04489f910721f0c3a9408990721a9c33980890ea6056e2f18b70811320e404486730d16204c40d83db0f6e01e435a815b15aa084441c8add1aae2d5c19f815f08b9084607a8b8282b719cc3458819072e1a9c28687031b3e25c4570858b12b5055633382b1179e144c5b340898ce620e40448079175e19cc3458813169a12fc14940898cce1a2c3a4881280f301e4108808902aa056c20e8ade82b7055407d849f0049055624f867309f220741f48819072e204c3b486a702aa0df432f89dd05b6179422f856505324d3c2a18b13094a2c820aac1550ade0a5c33981550ade178427c881d07d2204c3b486a70bfa077c159885482ab127c33980fb06ae34c441f81548113084403c815b01120c2c1b083250bca178c48184a514290c9603c821102b60c2c044832506c3127c07d879d1aaa0b741b085e50bc624642558a1486c319cc27c88130d4e199c14c8713095635342858c168617056c108867300f213e440987690d4e0c2c4ee884905b6117c14c86d910a90c2e044821101f60d84185408982b60844339807909f2204c35386670faa0224001863105ba15fc3b988b91a9a205c5094089811215bc14bc9dd102e1592044c49f0ce613e4409866701f621cc044415b842219cc03c84f910261a9c333829702b612a425282dd1a9a0acc2ef8c1c895301e4108829702b603d446f832482b719cc27c80f51026199c286873502b6129425885a31789056e33984f910320e5c40986670b46056a1bec0f50bf61a24280850d13d631442b2858b0fb903d607d80f4852f084424f807906fa0c9c14b84a9064b0b7419244a981f600921bec211093e01e42fb829700ae13cc412867309f2204c353866706fa129416e8d4d0566178460d437d8ce61a9c417837c852f084424f8673052e140c41b878f105603ec39f4297842219cc03c84f910261a9c25480888527199c07d88728113199c16e8d4d0111084614b829304221454213c67309f2204c3b48426852f0a4c108867300f213e440987b70ed21a9c3e182990bca109c4fa8297146515fe481837c86bf1cf420e812c852f1d744584293842201e4149829706be145433984f910261da42fd881d07d2173a1afc67309f2204c3b485fb103a0fa40ef87b7102a2c7c35386670b42266c59242978ce601e427c88130ed20a4c2fd881d07d2077c14b821110320e5c3db861d06be1f6a149c21100f20a4c2bf85150bfa20f633984f9103a0fa440987690b9f077c58f457f842225321afc5030d9e015c17c8b1105ea0b8c2e78e0885270a5c108807906be0a4c2bf883d10a317842ef8cc8907b19cc27c8821902618c635382b2852714843678d9d052635ac17a8beb0b9f3894094810c86bf0a5c108867300f2) (ReplayFast.packedGroup 6 0x2ec54e8c0115860d14547400380060186045807900c2001402489488117001403080790116268455780fb1b5e2a82045c50309d6252440980fb0fc61f243ba833d1181022614b899110f20a2407b88b280f3018400286a70d1201e40248089131e022c22c863d13c619bc44a85e5024d022e002806100f202244c780490d4e13ac5f0881b0bca0f6c4ec89d502aa276a044c0490bf21a9c344829701de03c407b83f101760cf41ac845909d62f8440985df0f6e11745338a9315320654045873511e101e60b780f3000a1a9c0ab80890bc201e20abc0f3000a1a9c0ab416f81e6018400286a7155e03ec6d78aa102af2f842f08ac280c300144a9815700c200144d04061800a01840ab80f30d4e2f8427585df0bc623844098a8b15021edc185828d0f4e198413582630e6e36020afc2dd14cd055e0ab8061000a1a9c07d80f511c22f8424f879d14b21e243c2833d02be29bc2598a8682bf1a9c333815f13b62aac1e887b082bf1a9c33385e3056a0f3c259893f14e9055e030800501ea263a030c00512a60182093c9b313b50186353800500c203cc5f089a1000a03cc353806117c2127c07d8a590f0a0cf460040f3800a02ee16e8a6c8113200c54a407993422f82030c5e10bc62a22002c079000a0184044867309f2204c02486b10d661adc551408980c203cc03c8a0d099e29da030c0bb00f202240308b59149e218433984f910321bb440a8667055246cc45e406180c2108c07940618ce613e440a80bb00f2199c5ac8061108e0aa43558b4880c302ec44980f30d9e02ec03c8b590ce613e440a80050cce0aa43528061110903ce002807901e629940248ad281e702ec03c8b59000a19cc079808909f2204c40e876907d201240ab8299024e2cd451f82e302be46c2093c67309f220741f4816f024e12bc0ca934f0b3625e20b7c35713e1056e0ca815a824f28a449889a681e702ec03c8b590ce6049c27c881d07d2055c14c80f306ae23ca0abc67309f220741f486ab11ca2cd40ca934f12f105560ca8a52824f02ec03c8b590ce6281463d8126800b02ec03c86730cce022427c8813103a1da41f4815716b20014521815516760b8c8d8869302bf07ec18341558a2a142c63384cf1941001605d807902ae19cc04484f9103a0fa440987690fc605bc0aa85030346001428a815e800b03ec2668473067a138c400800482ab01e405d8b590ce613e4409829902aa22aa0d1c5150a1628a42678a3482af19cc04484f9103a0fa405d807902ae290c65a8195269e27020abcb590ce613e440e83e910261da410681a3044e0b8c09881570611089e2888b34841b17bc51f89f1032a36b20d1cb590ce613e440e83e910261da4455889511ca06dc4af416f8bde293a0afc67309f220741f488dd134d055635588e5036e25e2093c8d1112904663218894817701e433980bb0bfa046407a829701de03c407b83f1067a0d6409384f9102620743b487b707d2077c58c8af50a2a12c422e412781ea2df45ad851509621d941854119817601e43398119011213e4409881d0ed20fa409382dd02aa14541868b1882ab01e404482dd194a0a641138cd50176108c08c41278bfa133409384f30277021c0418942824f03ec2668ce9024e007c29a412781f60d443024119817607cc03c808905ba0464569867309f220741f488110ec2204c3db8769024e317c59a827d05c604c48d882a105460c240b7813b034605443a588b10419049e0ca8bdd0c7d046633984f9103a0fa440987690d1203ec5578daf04ee1c4408c85fd024d04660ca859b169102ee03c867302aa13e4409881d0ed20fa408c85fb03be2c1c03c867302aa13e440987b7017604643b485fb103a0fa40ef8a0d02be17a41af8b19168a143402b8af516560036258800c86bf13e440d83db16322cd40ca84af16ad057e16e8ca50531046608c8079188104661f980791882055403c867309f2204c05d82dd141a0a6432487e3198a365c63a40bb800603d405d83f3188102ee33984f91026199c05d8c2d0a221a4c58340bb85ba03ec33984f910360f6c40987e3102a145c14c88850032251c19e81190176057a19bc6ab0531057e0ca884516ad055603c867316d6145c0af85fb02aa03d45be835f171a130c1498b9911420d842f48bb70a1a1cd45ad8bb109620cdc377800c86c32ccc44a435f8ce60d6e252834f8eca16820aac15f00f22dac28b8673174603d45be84af0d16204c3db830b051a23445998661050205546c085e9176e09ac39b826282bf01e45b58517175617b4339866702be13e2192c7e30f6e1384325845a82bf204c3498ae282b712bc529412783be2cd208cccb5080a0b5459a4089977601e603c815b02be046419280891082109c33984f910261a9c43082b28233057c339815b09f220741f488130f6e1da404480790d1217f41928841052e264407780f701e2077c2b5847107e20cf41a983590a8a0a242e3812702321a041a7849705ea2c7c58887b30b490d3e68a8af106160dec6a28b1a864b022403c815f02b6214433984f9155e208433984f9103a0fa4409876906f60c94353837b09ea0a62192cb1f061b04c40ab830c82bf056c044807902be210419287c308460d3c6b3863f032a29021abc19513490d3e33984f910261da435385e508be345414c432580f202240af88410bea)) (q (ReplayFast.packedGroup 6 0xc6c106824109b6108c31a80970d5a3934004407985860014368863b0635019e8588f4d03fa435a030d12522460e7c76b40539ac20a3a002c0670009009e0478312800b0014161802719fe0832015c2c304c5009e1618005058a33fc01580270b920f92013d32b0cae197433182c30bf608fc0d74005893e00141618cff26561e3414080ef01ee022c02980370f56009c32b887f0b3e074c6ae89c9134e25a44d68673119d009e995878d01ee33fc029803701161eac32b865d004e136c2e386d3016d014e045800500c2014c5ff4061a656198469d807880a74cac14086610cae19743c6806101a615dc26d80530fa1022e161808b19fe009c26d80bb8da6015a045c78d265619840028d8100f201845ff4079a6560a0432b82c319fe127c002887f01ae099c5068327048235744e489a7111e022c12e823a80c3172416186cd0636090c00284d715a603bc24f8cd500c2179c65a85dd01e5018656980bb18be01e403040d789b61b4c08491ba804f127c0028026816f0b0c07888eb063608c417e820502be02dc0cf40d39b0217ec3a1805399ce014c20681e51a8e0cbc05a8bda811f36ec9188434800b0014033c2c300ed001603382c3051e03bc14482810e1e034c3448267048235741f2802b093e089c04780d70009089e069806705860a3c07b828905021c3c34482670482089c6ae83e506d2351c12e807321463dd46de815320c5099e16186651316136c1fa422785860a2432e868907ca1b4c03991bb0a42036c13740678586034c34480671a49035e161828f01ee0a24140870f044d00164ac88b901ae25ac0028966841b0fd4106831284c7199403982311105035e33988470d4e25643a940778e1e0a3c0268077016a02cc06b82fd131506be14780f7011222741078099016a06ba11fc28f01ee0a24140870f0baa083405980890132339a033c28905020a3c38780f700ce00ac2168227913202241a980370aa1019e144865d09b6153c36986650aa6019c06d87f0841b04cc38685d4840b08fc48541fb8cd606820d8cbef1b722fd20d6c2791805068e065819682df0154147416b9aee09ca0b1c99d07a226d20abc1b70409034e0ab816301a630140b1816b036231e20b5c2c30da619940b1816f03463854033877d18f2326414780ef02d606b20d1cc79034606c62518c9881a7055c0b18c0502ae05bc24f81630346127c0b182c30cca1b4c353828f01de049408280670efa31e4335816b035a307c0698a30835b10e42ef86a70f5e29720d1cc790a2a068c3ec8cca834710e464c416f82c633620b5c2c310f217ec044826711b6079447f8ce682c70b0c36984d709fd055e1618157180a32fc66c85df09b614047098d7b0d4e10b40b1808914aa274416f88ee82c731e464c8ccb087214ea0afc1ad0cc60a220abc6cd0586362418d41558cd2203a069c33f07ed00ae16183f500e5009e6e886cd058600ac8f2887f0cae0a2c475831b046233545ff8027011e220a013c6cd058600ac8f2887f0cae0a2c18d824311d60b8407784d715a6194445f802680570b145ff8cff00560b0c14784d70d9a0b0c077812511d60c6c08282e1048633545698027a416009c2ee80d3017626ea013d20b0d9a03cc6428c5f157a32d42d3842d0f6a33f49778c9b004e2cd2079d20b0d9a02ec2f3832718ce323467e846319421edc293876e81a7482c2ee86c50176321462f8cb50686169c21687bb03620e444008a3e8177189c3fe87b70176118c63a40bb989e2134646402b99fe0b0c14784d7005617e4216402b858616b407b84d7051221dc140802b0aa20d4c216408b85b225e2030ccb5166a1aac030407985b22d22030c66b055a0e441a184e10c9605aa02bc31b0fda0c5a002c5150d4e177c002400d8a2e142c5b240058c821d4a001c003000a2b2a001c0050006049c002800d0116000c03c86a701a6018405d898f1112015a05dc6a70d12264414b808901de03c407b828701760bd423883f100ae171c19e832b0bbe176c54c80f3170d0186030841d01a503ce54c84b114f5034e0698005001a03cc00186a70176015a069c005001a03cc04580790d4e199c069898f112a292c4638a6d13c2241c2ff85cc81a7001400680f3011601e43538703118e055a02bcbe1153a12c453f400d80c2000c002800d084624e2006c06100f2022c2618003000a199c0068423131e275c14988130d4e199c27c88c71b222784547883b07a20cf43d8400d800a018403c85f30006143402b8735118e108c35384f902ae204c2f187b715022a140068a6e8117000c0028127000601e403086a7000a022c4c780d311122962069c00500c201e4001808b0852108c4c786a711c2055431b8a69150629cc258886281171a9c0b1808b052e2aa407880f7017613e41f8889510260cf42ef87b715321f94552408b8bf61a9c07980d30116057c54182dd10c62254258892913d6345a0afc67106b5022e457808a81a72a440af80d282c7108c39a89290a1a1a9c0aa84f910261edc0ab85e3100e2a0a0abc0bb1129022e045834f14d105563538a6715222a0453884ab02c503ce2ef8b7680f30014030807901e6049e28a8a9c81e7140c26684cf123603ec239833d155a24346d78683178e142c54f408b94ce129453440798006001403c80f3158601840028667153a203c20e8a7e80f3) (q (ReplayFast.packedGroup 6 0xa04330808f18f219ac05e89090f1a02ec07787a1197d02f66238a55012217c44e8828f15a2242417a8be31782280466c85f30e6a15f40e98cd1062a07047a7408f801a19843318243011e048c05e40bb8586001421480ba813b02743c680ef03ea079c4a681a10d5604c43ea8a58813b079c0fa87d5129a0bd43e18aa9013a037444a41f583ce00343318dd101f61f0c67481f504ee2aa43ea883509f2225440986490d561f8c59e884f161907d633182a083cf003414182810cc2000c00282c3088e1e442be80578d82015a0dcccdd217d0036404800d051a27fc0dc932b03ce350417a8be3188e295407280911e91079e5f182f512121df43d7873504e203c41358def05920f9c12e41b9a656000a0d0cb1f14c62174594413192c609e442e837881cb332c50e8a5481bb1aac6d8897f167a06dc4fa409d9ad635646ad823b0c6e0d143558b0c801b1a1c006828d01ca02749958ca50f86099400182950efa03744e8409da6561a1c006828d01ca0bd40018be3013a1e9c07b82e081cb1ab4072409d84e2184c07881b9225d0036006828d01de03ec995853305ea000c4468be300ee389c098400da656003444289ff000609943ea81f503410036995828d0f8603ec00181e7001a083414c85f30f4e20cc0e98429013907d6414829903ea095a078c0f1049d03763ea8bd3055a0e4406e8a49054628aa170c56b0c650a5650f8c3b187e26745b7823516150a4e25f8784850f029c76581d71db509f616e858484eb0acc3f740f19b962ef46e58274806b03c407b803484f30b646b94275849a2822139c5af1a7909a60db811083eb07d45308a8d156a04fc4808d0a83eb156c335827504de07d4139827d04d211fc5d9876b050d09ce1a2855b16822c9c59781c115b6159c27687e108ee3732134c27d0cd61574474847f0ec61f1c699872b173507d65858c3b16de09e461341e78006334c3be8275121209bc14988290cd607d412b81e70aba09a45538a61159a2a341398ab484d309bc134827d0529079e1378c3b03ce333a14ac1c10aba0a543008cd884d309a45a041f5800627244e1896d03ea25f2134cb4b04d2162a16bcd3f03a5079e5d981e7050d0aa61718a0085270a4c5c042a3868a1002150c9c71a0509d613a8aa70cea2b1213ac6770cf2324212bc0031592095c5dc40dd836e09d41fe80dc85331ebc14c8960853b0dfc43a4299936a142c4da89c9135e25b44be88f71339095e14e8b46813b0a641248293013a0a8413e829d08be1bac12b42a194fa2a345538ab515920cfc251860c853b32b413c8ccc813b2d045308b2f16162d1c0e083d10122438404e8f54853325844ef8a4913e609e451c4297878e33a2149cc57153631bc4d48b1d04f304fc357426b84d6287c2f48a5084df0b7416c8ae684db32ac60241a184f22e02098c13105ba06845734131914635ec15482c902620ad20d0cd7b04dd04c63dc83d507ce0a4c14b813104da0a62098c2970532068409f8131157d0a6663e846319390a5e6298c5719e6318a149cb1d164e118c59b428f8a2e311a145c6690b39095e12b8b40850f2d046538d851589095e6488ca718761c1452440e595ee095c072427991462a6c62b8c5318de31ac58e8279143609f41f3829c84f32a6c6398a2b08be2c7213ac4fb090a1564666400d844e28245358b6f17222b9c0068b9b11ee2ee2139c601073109be5cd8b8104db06845d3426b8be217ac6214269870a0aba133c5151b4509960018cca84c719a43ad426197fa2f341e88bec83bf0b5415882c90ef60f9c0ef423b9ab6356440f8be2844f08ec113425d800629540018cd7169e2f0422f8ad084972b942ea424386ce0d5211fc365116508ee16b82db15cd089e4f982d51411067e0cf8227198d08be59c8ba905c62b02113c5e70bda310a106c5150a16315a0fec2991585078643381e1115107a6269846d035f1b0c34f419f8bd2179c61b41118cd21c62079c0bf016609d2057cc99197e31e425080ae81b71ce428e88a5006902be66b8c4718f2092c6654077997e32cc2938c98800b0b0c00240278be615f2002c0770586001432e8288800b02bc01382c3000a130c08840af804e0b0c33280af04d200dc13280270da60b0c0028317098621ac09940af804e1b4c161831b004e1b4c07991bb05860a2400281ff04c2036c057819f10f2264426181af1326022a0cfc2c30b920da41068db681e70b0c05d802681b701cc01340af8a3e036a013c2c3020a00149058cff0586009c05786d1063502be013826901e602bc3d6803704ca067c2fa82c30512198c32b8661035e07a42be85c50de2083411340f3804e0b0c0578005071e1a0414486630cc203cc31d86f111b1009e6c482c3004d02be16180af0da20c6c16180af0da2067c2fa8cfd04d2001414782890cc6195c0fe89ab0a6d089e1bb89ca815f02bc0cf82c3000a0a3c14486630cae03dc0fe85450e7236241c38312815f02bc01b89851aed07f60fe849c841b0a246ae82810481067e0cf842c83fb046c24941af82de1eaa0cfc19f04da10ba0cfc6d105860c6a06dc0db0dc610c20afc28d0cc234ea079c22f0675035e0b189c881a700c41b740b78b7211ba047c46b0d8a15f2045ccff05f900166e8800480f309044028318800b0b0c03b80790586001467f82890cae0a0404686d109ca) (ReplayFast.packedGroup 6 0x3840cc8022820f02cc1f583ed18d2312c2c490ec8027042424f828521d203ec26d8475024a046c83a8ec72002032c01f81d300de004c379928b020e05dc14880ef000a049c5ae833917e5074e0f7810901f641d408d9001024a3b1c06584db08ea0a140598dc7059a43cc24486290c7610bc0e990f121ea437420d821f10de411407b8014802700fc0658475016601bc37986f525160bac2b68013054e0d2214dc5c921e5042607d810911c643ba084c109055a0a6a084d0f102120ab646486c903df02cc21a41098d1243bc14290e920ea15040f78109036a06f487541ef850a43a40598541021243ac0d990ed0642104c0f78ec7007e0e8c065806f03621bcc26e842107ae0a9e1f5842e853714e40c58758850b02cc217907504f3101c13c8f4c84ff18ec43e427980aa054c13c9044835b06b430990f483c3078402a828483c30154194836b0b26021c0e490d723ce43cc2d68005011209fc00181e0850b0ca4393427788ea479a120d0eb064206cc876423d874208ce061882c84370544822420582a613740fcc3952089074e1db848d090e15c20e7c1710377047c80040ad87460e8487490f3015a43aa0d3c6e1200106960ae8fa2816741d406a8f4d02ba3e8c059818f82a61ef4822417982a641120a2c269023640020a1c2c72241050636487ca827b19ec34d411d8a3e347a089c5c5113a058439b865a821b336c363410988ee0e743f4879305de12da045c47500f31374299405d9282291a004c02100661b94004805d023a04f435686590ca21aec1e491f303760f84084863b0c5207e40d385a9021a161c18c8ac680bb1874356935f03a6201412081cf028216040868011028602fc11e807f0792393497581a70376108c02f853701160692004c0210dca041401086e50062002410286170022489c089821b054d002601086e500ba002403c811d8406004203cc6ad0cb21944010803100660f248f98549037616a40a2839d021215d40c7405d80421b94356803100664d7c1208805039e05040a1829b021a004405f823d25d60f242a492271c9a069c0dd814502260fac02f8419043605e447e811c8013008437286bb006609dc0048805021a01e430140098d5a1aec00482050c2e1fdc0868011098a180c1198318801304f435686590ca200c401981a7035a16042d48375071e0cc40dd8011001230cc6248d6f02860504971805c84ef02f401086e5025209dc08485b114fe0084372803303a604f461a8bfa8407001417a41298d5a04a45f68203050904a632886bb0b6e1a6c08481290d390a1632c81c71a3907a6264828483af03ec0eb81e882931b2c0a442a3858e07fa150c2c70d21095e33d8256853319ec046c5b10119075e331920e838f17cc914857c8337017c0408411258d010e0cd804303ae071a14ac38b0b3d0a3e77684e91d3907d621c81f484e709cc0024287836e25b2142c67d0d410a0e2c881bc82d702cc05f863b0e160efc0b54279802a0a22134d28b24e2120420b8d5f0081099636591ba81a70074069425da1d6105c87841e183c2251212bc5ad0d39093e2fd8826847708ec16741bf837e28dc2bc424389b2001211dc441050a189211cc6690a260a8a058c0b10c4105f60d9817d081d02c63fd80b08463311c1a28c78840704fc57c41f58cd21f4a0f3c151040506869338316831317bc13441278006003400281890c8e19cc55486d7024e2a7420e89a109d6204c3db81e708ad06266e8800d031213e440981f50462178435381a10d6e19a4161843d0d262cc421d8b1e846314744528739041b4cac49e878c83eb374427c8813031200140068ad3083e335452d8b4883cf03bc3c6408f8e72023a0d0c8950a2a1d5c6324189801a1074002400d965a0034001402380b2008a075c50b0e89022e115861080e70b642774015810a03aa006cdd1001a0624039883519fe015c3c680ef011600545478c31188a2c3433984af1b52367a00ac5ed002a0d144d0832510261a5a0c4c073106a33fc02b8ac3199232dc63686731b5212bc6cf8b3c801b003405dc2c309c9022e05d8673153901ce29e8005058601cc0d084d50462022c0b68189031a04cc1da83c32452459c8ae9171179645d20d0c2c30cc9003667f800c802b005415c86731581003601b8689001904c62a4844e8247029c1438ebe8233143c3d441119ab2180c1bf8ac681cb06545a840dda17e439c0eb9120817b001400140af832a29b202bc057015e001416180fc8177253458f8c1518ee1aac16c8ab0815f2cb40014057965a015a04ec6cf1aa5015e02b8037000500360068057015e03943ea809d0176037405e40e585b21f0206ecdd1129902f605e86ab112a19143398111036e278205eca6313ea19cc0db811881771f5452b8859167a0cdc561409d92b21f5404e40af815e02ec28184bd129902ee3e180bb0d561f5444a86450ce62a3c5368ac30472278205dc7d50f862cf45748a63161a27d411c86730c922252057c7d50f8602764cf896f12fe145c19b408f8a8a4caa02bc003000a4cac161828105061e44223805710ed003604e800d0cc6311c52a8091011e332c07280bd18f20d1406e878d017603bc05740dd85ea2f8c7a48315219102f66658669188e29542f889090f5e374407d8be3178233a42c28cbe811f02746238a550be20a3c64c87af001a)))) (q (q (ReplayFast.packedGroup 6 0xf5a033c10921d600fc876800b1f4611d42458cf900ce4002084c00b016612242a783b1085e10d48f387f30a66147467784db020f16c40a0403fa0ea00fc081c0231e9900fe1ff803e80cf47b461e403fa0ea00fc0598067076218ac0d940418082120439087970d7100fe01f8f4d01e6012c05982a482030ec41da80f281ff002c7d18183043641d2079c00b0269030e061806e81cb100c217851f06d1038e0058fa308ea123c081900081c330f4800406780ce3b1c01f80c5838a3d32033c06721d6002c7d18069018a1bcc0ae8f4d07c2252c27b82cd21e209a40d340c9877e43ca062c0cb00163e8c01d8069016601b4037839b086209fc87940678016086c7d1405182ba3d3201fc02320e900e60ce90b08047002c0d2401388ee12040dd90ee8017004c0119001001643a401c90ef022e3b1c1d1805520e9004e02890eb0046400400590e9007243bc009853d0df20bbc033803f23ce11d408b8ec7074612dc009805121d6479c0ff800d0846015c14d403f80ce1bd417586f300a243ac0119001001643a401c90ef01660c7419a8331066643b408b8ec7000a41d402c83a3019643cc01f816119c2139c7a6862921ba0fb487a821f16a2064439d403f801643a40119001002600e408b8ec7007e43bc1d183eb08460d242b491dd0536024e32b814880cf02cc009841d02c23d34011900120ea054c3709044804703fc0118ec7009a014487580b31a19008e01c802280ab00fc6ba40518016004c0598dc700aa019c7a680510dee024c80080e308460fc4132841d0535024e02a8013007243bc00590e9073a11ec049841d17c9024e01c80ff00aa02cc0338f4d0dee17f41ba80131b8e476c24a406780aa00e4877800b21d20e741ba8013083a024c800847b17ca12542978531072a019a049c055002610740058423007243bc874839d022e024c76390ed018a10441c185810359015601c90ef001643a41ce80b302c23d3402a90ed07da032480081171d8e20b411e86f308ee1084878891120ea062c10240c980aa43b420880b302c23d3400590e907da00e4877839d08f61ae4522879309ba47ac0bb930f2089015605981611e9a0dd4049900100aa097483a815302024112049c03921de002c874839d022e3b1c41686f324e21fa48788cf700cd015601c90ef001643a41ce80130a7a11ec35c879305de003425b400b8026024c28c805521d6038400580c881c3038402ac0130126148423486c500aa0ca41b88ceb075e0b9a005c0b3012607947a680130a3200e4877853d08220c8c0728ec7022e400423d9075070205c406387930016054c8f582ed208a358c497839505ca061487340e58166024c0f28f4d007243bc009823d08ee15348784093807243bc04990eb12963d3444d90ed01ca3b1c11e847708f643c4800818b031e41d2072c0e5012643ac44d894b1e9a00e48778013077a045c800907508f62f940a9871d092a14c40fc40e581260386875803921de0e8407040938072004c68d83ad03fe07842308093084634dc14d4093875a015400980b31b8e1e0c00784308073041c072803921d2119c0f04039823602cc00981251d8e04247a68039018a01ec02c853d1b8e154c2a7907521e205d409890ed08260c841f68153208a02140a281a301e61e94050925d0e12024c38a40f385fe43b46e383d709ba0e540c290e7060a437437180f2828b031401c8153208a02141f6817500b202cc6e387330e621cbc92e870110da024e3058093042e091487980c102d64372098c013020e039426181b2823702cc00981071b8e0ec46c58096821302cc0098dc70dee15540b0410781ca004c2a9854f20ea041c87480551296119c7a6827919d647d447f802d026205340bc4107802641d42a790f1024a3b1c06590eb073e00fc03781450de5039626a801281c348a4763409b8136025a064d1d121d9022e87a821f21b9019e822815320e9004e04580b300260ffc0b040138026019c76383c321e5019e7a680e121d2004c1cd90f3076643ac18f8067018a01a405990b110fa18ec21983eb12ba06dc4764067802643cc1cd8f4d105a1bec3af86f50e0202cc85880c908660fac03340c98c3a18ec31490dd21ea087c966406792ba03240f98067045a4372045c0e50116046c877408ba1e6039408b8ec701c243a4876832100260e6c1d990eb0822022c7a6882d07da08cc379847508ee108487883d703160962045d0ed00260ecc875841101c243a405980e5022e3b1c01f83210736058483a83eb1aea1bcc93884210fd214b41eb808b21e1039687680e121d2004c1cd900121e60efc1d983c321de43ac763847b007e33e43cb86fd1aea41d2070c013077643ca011c0690265004e83a8109024a004c14280e100460b340f790f30b6213240de40e1850a43a405983eb02c2041c7a640238212001408d9001002613245f2802301ca2f22011c28521d211d4011831f0481008e07d810908ea03dc0928ec7050a43a401f80cb00de1bd417586f30842127c13380ef068e10e422b87b50f7e008c87581b321da03848228015033206c42098310833343ac23a849f1b8e43c424187f3061e19b42cc858f09bd0386210928b04a6119433c8482804704240928ec7050a43a401f80cb00de1bcc210801304d243c445b84dd0a3a244445290ed192e0f7c822803500fa) (ReplayFast.packedGroup 6 0x7c01a88650af5013621486cf0022155c28f84230be6232a023c4290022108c2f986cf008e15ec48286590cc2194c027832f0097147c69140478c36071c02688648023108c72685f30d9e10ac2a680470c5218ec00891da808f17cc492865923b500462f986590dba00440e3818d0d0a0eac08683fb041d00fe0e491d7007d010659682f4807f0cd42be403b80ae301201ccbe71dc900be0ec8dd2805b2f040ca8cbe805319a415a81d107a60ba2011c1c10001003e2f9800f013a212c094814b029e0dfc51140198cfe244a00bc6c91191004e16b800080170b0c0188029005e1542000d075000205d401f90ed00163e8c08490e9008e00b401c801307360f041d88ec721d6032c037925d0335004e0058fa300a200e40168109000205d401f90ed00163e8c00b90eb00ce066c01d929f0025005e00b8451007200b401f90ed0002104c0ba80810166371c011848f01c640048f5805b0032028a01dc02d00163e8c08490e9008e00040ba803f21da019c0cd92c324ba01bc67c80411d8d008e8f380210076026420480228077102c6c5809e8047025c36384350d92136a00bc00b1f46086c01c800b1f46371c00b815d1e9a008c06580cf1d8e4374025809a8047005c01c80232002047c01c8553005a002c7d1810921d2011c01f90ed0002104c0ba852501023b1c02c92c724ba18e4037871d03960b3422691e6804700e400b8553005a002c7d1803f21da000420981750102037c3fc8475090243ac8f3803106661dc200bc0b3002e10d2009c2cd023e004c070401780163e8c00b818318d240040ae8f4d0032002c7d180df00b60fac016803f21da042487483210002104c0ba80810ff24d9c23a8481250243ac1eb91e70a4e0d446324017807200b40058fa3021243a4023803f21da000420981750102005c0118f4d003200ec7638059258e497494f806f059a43cc07181bd0b62136a01dc02302490066065829e802f002c7d180b3003203b417b8017003a0264028403980163e8c0a890450dc20312016c001016600ec23a802d1d8e00e40208d2d21d50106009800080730ed41e090eb08ee43ba016c03b000200b408090eb08ee0324877402d80d200ec23a81091b8e00b416690f3037a16442ca90f50dfe08ac11290e7046e435a016c10900d200ec23a8217001643a400080b3007243ac8f3802d018203fc095403980163e8c02380a500de1bcc10b803f21da104c1c182690b02400402090dd007218bc30c4039a1ea18248798039180500ee052800b1f4604248748047007e43b401d900100be3b1c03680f3010643ac16680c28107085c059848f23ce06f401686df21e6439c2c8822b21e901b60058fa3021243a4023803f21da0004209839b00de1bcc37c927105de1ae487583b121de150425a405f807640040058fa30166017c86b8223044a439c87a864f010a020c69a405f8076400402090dd00163e8c0ae820b1e990106059821d0432087c87390d721ea021c327403b821243a40058fa3000230f401d8ec700463d34128800b1f46037c01f90ed08260e6c1da804121d500ee8f586f9253e1ccc052821700163e8c08490e9008e00040ba80b300de01b41cd90f3007210d429e819705fe091c38590dc807318ec314808a800300fc876800b1f4643c402f80a10822105487590f5015a031c763803b1aea1bcc945800121d20eb438d8329200209dc61e4001a1e2017c01f90ed01421044875841521ea02b4877800b1f46031c763803b1aea1bd417586f30e8e02cc2298321068e0fb41e68f4d02a2020c82281870002160c86b803921b9031e878805f007e43b4050841121d60ed4062818b0922479c0188b2d02290316005812e815b002c1cd90f30506124409740a1818a43d402f90ef014202b476380c70205028606290f50142439c0b990f1007e43b4040800b1f4602cc0688ec70076032c08b822302360002068c02301a1045e02c8140818b040c06290e921e202cc6e381310736165c203811682630284873822b02e600fc876808100163e8c0988ec700b200ec0658141a47e35d2098c0c521d243c40598dc70b2e101c1de81179b16476c21740c58142439c115817300be43bc01f90ed0102002c7d1845300aa3b1c062805b200205747a680c7022e00fc876832100163e8c02383470f0e10841eb84dd02a218e482240c5807e43b4040805f21de0284873817304560154763800b1f46031402880c787360942062c03f21da020402f90ef0142439c0b9822b00aa3b1c06280c701a33d3412d90f2818b00fc876808102e608ac02a8ec70642002c7d18453008e4b1c3c5834707d60fb4062405580b20e8c065923f00a9028602f800b026a002c7d190f1014243d406880508143002c08490f1031a02cc1fd80a107de021404182ca814300fc87690d70bae43a40058fa321ba42c40ce815d0ea23d3405086e7022f0fac0e2410980163e8c4a5805080bf017c87880c90212002c7d18117059a0574092c2511e99045e87880c90a9e02cc21784350806371c30390f280bf43c4064800b1f4602cc02f854f085e101c028405f8192017c033c0c701960a7c7a6405f807e43b408490eb08220c8c064806721d2153c08b86f500163e8c023805f010202cc0378ec7039e4d9c10b81030106030408dc1870435045e940803f21da02cc21783eb00f2)) (q (ReplayFast.packedGroup 6 0x332a01acc6102be15ec2b08034807b0b1c01e40278c76009c4a5889c804f009c2b0824f132200d432d405580b2015202dcc79197e016c5a7405f8cfa112c24c401d90621c9a005c01d001500f636485b70141008612b86c11a21004636487de800f004465982bb136e2adc0088cb3000e2fbc163820100f5004602b8ca30d1201fa003c0111946001c03f4011800e015c6594007800e19ec046839b000a004426b8cb1136e134c62c800707362e7412a805f194616b40108ab70582362489540218022134c62c89b704aa135c3358267195e177c03e4011800e19ec00882c7029100464db82c5173a001c0da8cb104aa00441cd82c71b12449a003c00700420e6c2e18061007a2ada030cca3057e2e7402f82a118b100860038ca3195226dc00886c9007a2adc3cf88e71842099c63f8c590cea0dfc01085a6807b26dc65481c10522024a003cca9136e0e6c01e8cb10d9217cc2db88bf00e2001c55b8c7f037e0a7201ec9b7195200f464f84d70f3e0b1455b8081173900f630e89b700220e6c29e803d012e28ec2f5824d0c4e1ff4030920b09922e7413882db1bf637e4158842d1082099a030c9b7195228ec12685eb0c4e1ffc23e853d0c3a00441cd8c7f06fe46ac1d4833d00d206f46c48060812f00f429e861d136e0e6c216809d058a025a04ec6990111025e5ce8255173a14f4008839b1b120654845403d8a7a18744db8011073600f463f920b09922e7412a8d89228900f665480b1195d00460088cb3096212cc2558c59193e246c63f4011893e0b145ce80111946017c62c8019858e3422008c01118b212b42518c9f054631fa008c9b7093e0b145ce8019156e00f463f84a7193e1b2c0078011196232a4040c25505ba1ba45984019893e24843cf867f0582006464f869f095a129c35d86c318b208ec63f405f80be0b740408099196622146578299195208e40aa8c29083e2fba049c2c70025020602f845104ce108c412405f80be01fe04c8cb280bf32c44db82550bce19a428a8b3100be2adc3cf8871193d01f63cd8b3080f7008c654402589ba022c03d807701f6009203dc13f09ba022c6e880fb0e0e2f8c17a80250a66417a014c2d9005101665968059024e015c4994059813a231402c886910b60b7403e807b00fe09240408093040e1acc0b383c50f024d3a040c2490102255403f8195012e027c0f58b38813f013c4aa40979102013e36584d7009d024e054877f269d020615d895480b301644aa809d00fa020403d80a7123e2314495850b05ba025c47d87410f9a0f8c0b480ef058e024c907409792aa029c49586cb013a231416e8059123e142c04f807d010201ec28f8097121e10fc27887cd07c605a407780a4814f027405382dd1189029e02c8955013a01f4040807b123e23140ca80eb087610fc47d890f007b19f401e4059915a029c4aa892b0d96146426082c700b1029e05382d512aa01f403d807f0a221d3c0ca874d0e521c941e287b925de1e04169864d015a23ec44882b710b61b24466894e815b1c1c44840a7813a2312052c51f099a0474674894b23a2155c1878bd481470a0414640a19aa21a7204fc139084902764aa809b84860b1204ccb2d024d025e36d808b11b607da045c4411a0612f41a68441167e1b1423482130a7d021e07c8c98804300843dd4085883a0032041c0fb1ba2214c001406f932e300c126892680db079c28240619db61cb434c806080cf06544c440258996009202fc6ab0551016e28381fa80b31f9c26b879f0aae092c1e1861b0eb200740c5811480a317a408c40098d5a0024671404f858e13fa026c2f50285011e09f8b38807f09c489f402385ae008a01ec2c703ad00861a182208037156c14540118b5a04f2007c5f3013a015c00d85b70846311c00d85b719ae00840078423003616dc28488a3002216ac02384290bc631e4659833f07a200145e082dd085618ec411811307420eac52a8091101a39aa010c01b0b6e10a46024011802210a400d85ab0be600fa008c01b0022108c0108e4d0c520132010c01b0c52006c2db85ab00ae003c21480110846203431d805b004244e413080d7007a06a4053403da28244f428491110bae30fc6568c7309d20cfc1d2877900a24142010c05b00b2011c00d863b009e203402b85ab0b6e0044211861d007a429485490ad0102035c010821f03b64cc483c83010352202c842403d80b6203402b801b0b6e0044211803d232a035c0ee90d0807b016c02c8047003618ec027880d001e108c2db80570a1216ac214861d0a7a008402f9199043e00f488281db1352215c4ca899d067e0e94181403d80b206a488f8db524ba00f4866405f99a214f406b81dd03b6434c04080591146087c39d933101461cbc18082f1034614a429586750c1e174c2e583d10b1a09d4609405b808e006c31d880d00ae003c2d585b7085200442118f071dfe098402d81630bae3b540d4812280b73c0c2848c3f195a31cc274833f074a3a7c3bc8051944618e424f8494809f013c75780cf1db5013e06680cb21110136026841308364662026d195082a4682010c17502f606040bf903d21363fcc0738c48801f003c2f9857d0cb21f3a007c6cf0022147c00d85ab085200840de85b7008e108c02b800f19a1008628f84b90aad006e2f9857b003619642f98096803717cc02680210036) (q (ReplayFast.packedGroup 6 0x4602012c00301f60d44030808b23ce108c00d801f0146172401f401b80f6009c03f8057003600ec001805101322c0409c802480a3007c00180c30cd2025c08d80510189015e013801b0076007c04b80c30cd2046c001802b165a0bd40048b01018900ee0138037806e007c05680a70046000c01d80518e0e027201dc01f012e030c33480a1239500de00f80828037009c00d800d003e030c33480a304e201fc08081168037009c04f801f014a008c06181010036003403f80910202007c04180c30cd201bc016803704120924042403780061aa406b800b0326344a013c027001a009c01980970186156c00f80a500460624042402780f600ac013800300c21724596805b003e02b404b80c30cd2040c011801f018a032409f80988057007c063402786ea009c0608003165a167c4ff40278006018404580b0803f3744001c08500ae19ac001801f001a09340138005007600dc31e85af00fe0b0c0158e1900ba0b7c0284037806e016c04280b7004d00ee00f80c3010a000c006824d00f6055c019403799fe009a014c0bf0a71007e042802719fe009c01b82730186007c02b807f0166144c02b802702320b0c04b802900f500de0858026803f007c0134003810201640428027000a02ec67f803705121e44061827b012e018c043800301560832001c1190182000c044808d007602f40fa40ab8b660a52031c027000a131c05d8cff006e4cac106838900c6043c05540598586009e013808100ae020c16e8119012e0acc3bd8b2d013a4cd4042402780f62cb40668059004e2f4c08c809d004602b407f805a819b033402b40278bee009a066c66b00b2026413380970bee046459681090105026606686cf01a20be202cc083023a0294086800f17a6003404280590492015c04b8119023e02648df410d801a025c04180a504ce046402b80850cd60ac43bd810c823f141c13380cd1b390476042800d00fe015c33580830492046404b807b10e2017400780590411023e2f6807e804f023c013411b8bc600ca08cc1190206030a08cc5dd0066179408c808f004e003208cc0810bbe00ca08bcdab041104562b18c92822707b4070410b80b602de1618002803700cc04b801a81170064045800501f6008c0568293067a006405b80c30eaa00ca05bc0fb0032023c05b40ab8da20682045c36d01f6110425d808b12ca1c1c09080ab0b66042a045c0190116040405584290032030c060855900c2022c04f84411ba2044c19e8d02822713ec3f583e9010a0034041810d805a4d3a055c0fb015612ec3bb80d70d5200640118785067a1e24045806101523744052810d011e042a086c0c304c60302085c4bb0eee1afc3c2835d0e0e11041c6810b12c902ae25d877701ae006422087850f1224541d785c10d1a02ac075410983be016a081c5e10065040602c800c81ff04fc06440f98016035c2364035874e00d2079c39f006903c6253803481db12b401a40eb89ba14da073c4dd24d1038e26e814c800f078c00340e1839a001a06fc1c3000d036e1ef800681af146c00340d18a32001a067c449000d03363568006819714e44ba853681931aac5eb40c7965a0272011c0c9018e142c01140c98a2a015a063c51100b9031602e827d0105008e26780068007000c01140c38006332a00fc003003d01660018058804b000c01240878006021a016c003005903060018cd0817b000c14340b3800608c2058c00304d902b6001826e8153000c13540a78006067a052c003044d028e00180f08143000c6d3409f80061e6204ec00317c502660018bd0812f000c484408f8006255a046c003154d02260018a9a810b000c4e8408380062f02040c00319b101fe0018c4680f7000c5a740778006326202ec003197d016e0018ad080af000c63c403b8006277a019c00319ad00360018a548017110c003400380ae01ec03b80030132295c005809905a2003459681fc801b0264577400b8006026402e4003965a000c04c80850075000e041800d013232dc63684af09d6206c1ed88130f8a1edc03d8033000e31c4077806d10a6323c00184c70586002c849814d1ad900ce04c8cb7126a1a24019807f175d00ce67d86d1058620c400e803300b500ae007802a80ff206c1ed815a80b733ec02d86d480ef018400640238522008c668407381f6028c14b405b8016036a00fc957003e023c02d401f8bfa025400f821480b700140308c79000e10ec3358957169e04fc161841d0016007404484e5029a0d2c6658cd920aa179c02d807308a601dc263905680fb456c8ab84e920a901ee59680bc80e31474003403b800a00ec561406f868210a401a4069868600d2030c0fb1b5d01361d58d2080770a440014035809a00d401d86cb058e135c34f867b17f500ee596800516be01a401a867b011a018401d8bf90cd2265c53f8c0304aa179c3cd8afa807701a401d8d1100690186030826680d32fec026c581165a265c53f81c1165a024c01a403b932e00ec01a86bd0d8a0dcc6018005009a09545af404d807617ec0028b2d0c062fe433485fd0bba013457d8917055501360028b5e807700ec0028b5f14222ffc4cb804d17f22bec01a823505322fea030c019006900ee002803a809b001436286bd006a221c01dc27100de2cb400280350c06013201ac03b180a2cb40964027804e00d202cc9d1036e) (ReplayFast.packedGroup 6 0x60b1c387801d0006000400380130016003c7028e07000a07540048019003613641338d9b001a037412f81b8801b26e44e7898905ba26fc03385d08013000c0088000800b000c1008001802606ac0048203000e004c0018001020e0014007862d086a03540058f652242010c85f400980260754000820300160024002800722a21c2c01c89c4800f004c005858103aa00040038203002a06f40068cf4802b001c1018009002616040ea800b002a454c00b81b9003d005e4968002802b000c2c0892d0c31003600585810b7e4542003c003000e482c17a80030b02001c006895100260754000800b076633d2006c00303e2004c30c40078006160400980230d4618640118021002616040ea80010016003c00b8d0f000e486429c9153229a452c2ec816d211a08a420a914700aa45441dc8ee4800f000c2c080210046005c68782c50026002c00687f5008a414c8a5914f09d2037c0038655035d00360108023002e16040058025001a45348098479229d0036001801303aa00041148d0f058a003c17d806b0bb205b40c2833301be01f4006916f22ea45ac84a83b9082a0154147400d801a0052012d01f22ee11e48b9401780060b14009858103aa0004005800f19ea011490c80168043000c2c0802109b2000c00986a30c31008601080130b020754000800b001e486467a83b322a1008600780210046322c0128027076645d2013c541076645c2012c3b3212d008e26c80028043000c009858103aa0004007888b1916136400080650a8242442c39098802f0004032888b08f22732009c01d0006006400980bf016a002c0078023002e45342648029086a000c00580091dca00f414c81bd229203cc8a3836901a603941fc8147000d005e0018009017e127c0108133002e0f62011c0030016003c8468013017e02e400884d904024534012889f019e008c3618135042203dc070887b01b61c9a012c013017e002c0078029229e1504645847908ee404c8a487f501d2343c06f4023800601d430d81e8804302d400784348027004c05f801d0016003c075914f00460084073908d004a414a009c02300250096001800b001e0034264914d0a82011a011c003016a003c10081070869003600681c1022900860018021241602fc00780eb00160bd48a780030992002c8a6800f211a15045604021817e003c075800b002a453c00ec2f50037026c001400b8006026c005401590862b02005cb2d0006002c010800300360054005803d131a2b1c01188d704e2126c00e887901260ca401740238006003c11780191ab62634005801b004603b400a82d7000600045f481db099204440de91248047000c01e80fd0b76080413882d715ad006e00180191ab6002c007822f001236fc2dd84d90046356200ac00b003621e407e8289132208fc00a401b8006002c01e898d04e235a400d8ed6802b000c005803d0059002e0018019000626346b580251ab601a40158d59001e08bc078826711a61eec1c888011ad21edc3eb87b5240a009c56381070012041400a915d22b21a540058003004e2b1c0838025005b003c216400b81e2003c30a91df003a01c401880e3001500560018d6b004a356c034802b1ab2003c11780f104ce234c41887b70fae1ed49028027158e19ec004810510be034c1b4836f0c3e15241968015005a01c4070402d81e2003c005c06d001500ae0018027158e00946b5800f045e022c6ad80ed00d2227c26486c322b205bc42f80d30b260dbc2a4844b00be1a3408786e10195009e00180250b02009c2e186c9113e000c0128d6b131a003c00c8d590cea08bc0788581022215641338d5b00d210e422a87bb07220e4c1cb84fd006a07646b24027800635ac012801903d2356c088806922ce28dc8ae4025800635ac4c6800f004a16d42de8ac7004e35640458267002607043348a6314da2b3c01586ab05aa179c3d4402b94da095456740278006003c11780191ab6128426c80250b6a2b1c4c68093038202bc8494025800625446ac800f045e006426c8d5b004712848b8401f87ba271200dc24d177d003e0278002801b26c429389bc801701e40028b2d1ab6356411780ed05e6149c82c87b7027e1f5c2a38ae88013002406c805280130b1c001c003001203d4004801f0006022c1b6800b001e00340418077010a017412480f10579002e00180090092025c054801f04e2028c052802300fe00340408091009a1ea2004c01b00ba007c05680230186009403f85ed0006022c03b80090cd2025c03d82af240a33cc06b800b004e134423540278006007c03d801b00ba022c03b8023018619a4056802500fe17b404b82af240a33cc15a83c5005a0024013816501de134407c4027804a01fc06185ed00360174011801f015a19a404b807b0006022c03b82af240a33cc06b800b00120d3409b81128037002421480268013025c004802b004a030c334801f011e0312004c009004e1b3c02580028013009401386cf0006147c00f8b2d05ea002417c808b0056006c0198445061e479c82e80fb07563f0c0ac8f6a806733b40014027806e00960618669003e025c01280330bc200ac06240258076108c01285fd003e000c03085230116009c09d817d012a01ca01dc01f0081009e00d802b0b92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36803 : (runProg 6 (evenMask 217) (s36803,get4 s36803 0) p36803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h52 h63 h64 h76 h80 h82 h84 h90 h93 h94 h103 h104 h117 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s36803 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R Z7217 u28 28),(R u1 Z4 1)⟩,⟨Z1088,Z5240,Z1088,Z1088⟩,⟨Z1957,Z5705,Z1957,Z1957⟩,⟨Z2826,(R Z6528 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4343,(R (R Z7421 u52 52) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5454,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2207,Z5796,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6745,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4594,Z7608,(R Z514 u12 12)⟩,⟨Z1608,(R Z5534 u93 93),Z1608,Z1608⟩,⟨Z2347,Z6004,Z2347,Z2347⟩,⟨Z3373,Z6865,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R Z5117 u84 84),(R Z7780 u52 52),(R u7 Z725 7)⟩,⟨Z1787,Z5615,Z1787,Z1787⟩,⟨Z2613,Z6272,Z2613,Z2613⟩,⟨Z3618,Z7045,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,Z7265,(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),(R (R Z5267 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2069 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z6576,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4400 u93 93),(R Z7465 u80 80),(R u7 Z303 7)⟩,⟨(R Z1363 u28 28),Z5474,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R Z5824 u117 117),Z2243,Z2243⟩,⟨(R Z3121 u122 122),(R Z6777 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4648 u63 63) u127 127),(R Z7688 u28 28),(R u76 Z582 76)⟩,⟨(R u1 Z1666 1),(R Z5552 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z6057,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,Z6909,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z821 1),(R Z5148 u84 84),Z7831,(R u1 Z821 1)⟩,⟨Z1827,Z5633,Z1827,Z1827⟩,⟨Z2661,(R Z6340 u80 80),Z2661,Z2661⟩,⟨Z3661,(R Z7092 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4146 u84 84),(R Z7306 u80 80),(R u1 Z40 1)⟩,⟨Z1177,(R (R Z5297 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u121 Z2112 121),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2933 57),Z6652,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4462,(R (R Z7524 u28 28) u82 82),(R (R u71 Z333 71) u103 103)⟩,⟨(R u76 Z1430 76),(R (R Z5493 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2274,Z5855,Z2274,Z2274⟩,⟨(R u126 Z3201 126),(R Z6800 u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z615,(R (R Z4708 u63 63) u127 127),Z7717,Z615⟩,⟨Z1724,(R Z5579 u93 93),Z1724,Z1724⟩,⟨Z2461,(R Z6132 u28 28),Z2461,Z2461⟩,⟨Z3503,(R Z6939 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z926,(R (R Z5179 u84 84) u117 117),Z926,Z926⟩,⟨(R u104 Z1862 104),(R (R Z5652 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2714 u84 84),Z6404,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3729,(R (R Z7135 u28 28) u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4218,(R Z7368 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1210,(R Z5429 u93 93),Z1210,Z1210⟩,⟨Z2171,Z5771,Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z6719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4534,Z7582,(R u1 Z398 1)⟩,⟨Z1553,(R Z5516 u93 93),Z1553,Z1553⟩,⟨Z2299,Z5918,Z2299,Z2299⟩,⟨Z3322,Z6836,Z3322,Z3322⟩⟩,⟨⟨(R u14 Z666 14),(R Z5071 u84 84),(R Z7748 u28 28),(R u14 Z666 14)⟩,⟨Z1755,Z5598,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6208,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z6984,Z3572,Z3572⟩⟩,⟨⟨Z1032,(R (R Z5221 u63 63) u127 127),Z1032,Z1032⟩,⟨(R Z1919 u103 103),(R Z5676 u117 117),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u62 Z2777 62),Z6468,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,(R Z7170 u52 52),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R Z7228 u28 28),(R u1 Z10 1)⟩,⟨Z1102,Z5245,Z1102,Z1102⟩,⟨(R u104 Z1965 104),Z5710,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2832,(R Z6536 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4356 u117 117),(R Z7437 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5458,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2220,Z5800,Z2220,Z2220⟩,⟨Z3071,(R Z6750 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z519,Z4610,Z7615,Z519⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5539 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2356 62),(R Z6024 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,Z6870,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),(R Z5122 u84 84),Z7802,(R u71 Z748 71)⟩,⟨Z1793,Z5619,Z1793,Z1793⟩,⟨(R Z2634 u52 52),Z6292,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3633,(R Z7058 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,Z7274,(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R Z5273 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2073 104),(R (R Z5731 u63 63) u127 127),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2910 104),Z6592,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4416 u93 93),(R Z7471 u80 80),(R u7 Z315 7)⟩,⟨Z1375,(R (R Z5480 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2248,(R (R Z5831 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4670 u63 63) u127 127),(R Z7694 u28 28),(R u76 Z592 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u63 63),Z6076,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z849 65),(R Z5155 u84 84),(R Z7851 u52 52),(R u65 Z849 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5637 u63 63) u127 127),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2665,(R Z6356 u82 82),Z2665,Z2665⟩,⟨Z3670,Z7104,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u84 84),(R Z7330 u52 52),(R u1 Z45 1)⟩,⟨Z1193,Z5305,Z1193,Z1193⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2942 57),Z6672,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4470,(R Z7531 u82 82),(R u7 Z337 7)⟩,⟨Z1450,(R Z5504 u117 117),Z1450,Z1450⟩,⟨(R u76 Z2278 76),(R (R Z5861 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3301 126),Z6810,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7734 u28 28),(R Z647 u78 78)⟩,⟨Z1735,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1735,Z1735⟩,⟨(R (R Z2478 u40 40) u64 64),Z6156,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3519,(R Z6950 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z941,(R (R Z5188 u84 84) u117 117),Z941,Z941⟩,⟨Z1871,Z5656,Z1871,Z1871⟩,⟨(R Z2718 u84 84),Z6416,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3738,Z7146,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4251 u63 63) u127 127),Z7394,Z141⟩,⟨Z1223,Z5434,Z1223,Z1223⟩,⟨Z2180,Z5776,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6724,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4552 u63 63) u127 127),(R Z7589 u28 28),(R u65 Z428 65)⟩,⟨Z1565,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1565,Z1565⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨Z3326,(R Z6841 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z5098 u84 84) u117 117),(R Z7753 u28 28),(R u14 Z677 14)⟩,⟨Z1759,Z5602,Z1759,Z1759⟩,⟨Z2560,(R Z6228 u52 52),Z2560,Z2560⟩,⟨Z3591,(R (R Z6999 u28 28) u52 52),Z3591,Z3591⟩⟩,⟨⟨Z1049,(R Z5225 u93 93),Z1049,Z1049⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5683 u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u62 Z2786 62),(R Z6488 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3782,Z7180,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7246 u52 52),(R u1 Z15 1)⟩,⟨(R Z1126 u94 94),(R (R Z5257 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z5714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2850 u63 63),(R Z6548 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4367 u63 63) u127 127),(R (R Z7446 u28 28) u80 80),(R u14 Z267 14)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2233,Z5809,Z2233,Z2233⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6756,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4620 u63 63) u127 127),Z7636,(R u76 Z529 76)⟩,⟨Z1650,(R Z5543 u93 93),Z1650,Z1650⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6040,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3386,(R Z6881 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z761 14),(R Z5128 u84 84),(R Z7815 u52 52),(R u14 Z761 14)⟩,⟨(R Z1813 u103 103),Z5623,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2645,(R Z6304 u80 80),Z2645,Z2645⟩,⟨Z3645,Z7065,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7288 u52 52),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z5283,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R (R Z5737 u63 63) u127 127),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R u104 Z2916 104),Z6608,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u71 Z319 71),Z4428,(R (R Z7491 u28 28) u82 82),(R u71 Z319 71)⟩,⟨Z1390,(R Z5484 u117 117),Z1390,Z1390⟩,⟨Z2256,(R (R Z5836 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u62 Z3182 62),(R Z6787 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z596 76),Z4686,Z7705,(R u76 Z596 76)⟩,⟨(R u65 Z1698 65),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2434,Z6100,Z2434,Z2434⟩,⟨Z3470,Z6926,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1849 104),(R Z5643 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2697,(R Z6367 u82 82),Z2697,Z2697⟩,⟨Z3675,Z7114,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4178 u84 84),Z7346,(R u65 Z66 65)⟩,⟨Z1198,Z5310,Z1198,Z1198⟩,⟨Z2136,Z5758,Z2136,Z2136⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R Z7549 u82 82),(R u71 Z361 71)⟩,⟨Z1470,(R (R Z5508 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u76 Z2283 76),(R (R Z5868 u63 63) u127 127),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3305 126),(R Z6816 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4728 u63 63) u127 127),(R (R Z7739 u28 28) u52 52),(R u14 Z653 14)⟩,⟨Z1743,Z5587,Z1743,Z1743⟩,⟨(R u104 Z2488 104),(R Z6176 u80 80),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3525,Z6963,Z3525,Z3525⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,Z5663,Z1879,Z1879⟩,⟨Z2729,Z6436,Z2729,Z2729⟩,⟨Z3756,Z7152,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z164,Z4319,(R (R Z7404 u80 80) u82 82),Z164⟩,⟨(R Z1230 u84 84),Z5444,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2187 u122 122),(R Z5783 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),(R Z6729 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4566,(R Z7594 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1579 u63 63),(R Z5525 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2320,(R Z5972 u80 80),Z2320,Z2320⟩,⟨Z3341,(R Z6847 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5102 u84 84) u93 93),(R (R Z7764 u28 28) u52 52),(R u7 Z710 7)⟩,⟨Z1763,(R (R Z5607 u63 63) u127 127),Z1763,Z1763⟩,⟨(R Z2584 u52 52),Z6244,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3609,Z7009,Z3609,Z3609⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1945 u40 40),Z5687,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2792 62),Z6500,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,(R Z7194 u80 80),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z7253 u28 28),(R u65 Z19 65)⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u103 103) u127 127),(R (R Z6563 u28 28) u52 52),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4380 u93 93),(R (R Z7452 u28 28) u80 80),(R Z295 u78 78)⟩,⟨Z1358,Z5470,Z1358,Z1358⟩,⟨Z2239,(R (R Z5816 u63 63) u127 127),Z2239,Z2239⟩,⟨Z3117,(R Z6762 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z575 76),(R Z4636 u117 117),(R (R Z7650 u28 28) u52 52),(R u76 Z575 76)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5547 u93 93) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 Z2377 126),Z6049,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨Z811,(R Z5138 u84 84),Z7822,Z811⟩,⟨(R Z1817 u103 103),(R Z5628 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2651,(R Z6320 u80 80),Z2651,Z2651⟩,⟨Z3653,(R Z7073 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R (R Z7297 u28 28) u80 80),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),Z5290,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R (R Z5742 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2922,Z6628,Z2922,Z2922⟩⟩,⟨⟨(R u71 Z325 71),Z4444,(R Z7514 u82 82),(R u71 Z325 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5488,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2269,(R (R Z5846 u63 63) u127 127),Z2269,Z2269⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6794 u82 82),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u14 Z603 14),Z4700,Z7712,(R u14 Z603 14)⟩,⟨(R u65 Z1704 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6116 u82 82),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3489,(R Z6933 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z885 u26 26),(R Z5173 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1854,(R Z5648 u117 117),Z1854,Z1854⟩,⟨Z2704,(R Z6380 u82 82),Z2704,Z2704⟩,⟨Z3710,(R Z7126 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7359 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1203,(R Z5419 u93 93),Z1203,Z1203⟩,⟨Z2160,(R (R Z5767 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4514,(R Z7576 u52 52),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5512 u93 93),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u76 Z2288 76),(R (R Z5872 u63 63) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3318,Z6831,Z3318,Z3318⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5059 u84 84) u93 93),(R Z7744 u28 28),(R u14 Z657 14)⟩,⟨Z1750,Z5592,Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R Z6969 u52 52),Z3546,Z3546⟩⟩,⟨⟨Z973,Z5212,Z973,Z973⟩,⟨Z1894,Z5670,Z1894,Z1894⟩,⟨Z2738,Z6452,Z2738,Z2738⟩,⟨Z3760,Z7160,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,Z4332,(R Z7416 u80 80),Z194⟩,⟨(R Z1234 u84 84),Z5448,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2196,(R (R Z5788 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u57 Z3034 57),Z6737,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4586 u63 63) u127 127),Z7601,(R u76 Z481 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5530 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2342,Z5988,Z2342,Z2342⟩,⟨Z3355,Z6859,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z7768 u28 28) u52 52),(R u7 Z719 7)⟩,⟨Z1768,Z5611,Z1768,Z1768⟩,⟨(R Z2607 u122 122),(R Z6256 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3614,(R Z7020 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z1079,Z5236,Z1079,Z1079⟩,⟨(R u104 Z1951 104),(R (R Z5697 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2815 126),Z6517,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3825,(R Z7204 u82 82),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7218,(R u1 Z5 1)⟩,⟨Z1089,Z5242,Z1089,Z1089⟩,⟨(R u104 Z1961 104),(R (R Z5706 u63 63) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2828,Z6532,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4344,(R (R Z7424 u28 28) u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5455,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z5797,Z2210,Z2210⟩,⟨(R u121 Z3059 121),(R Z6746 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4602,(R Z7610 u52 52),(R Z515 u12 12)⟩,⟨Z1609,(R Z5536 u93 93),Z1609,Z1609⟩,⟨Z2348,Z6008,Z2348,Z2348⟩,⟨Z3375,Z6866,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R Z5118 u84 84),Z7797,(R u71 Z742 71)⟩,⟨Z1788,(R (R Z5616 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2626,Z6280,Z2626,Z2626⟩,⟨Z3619,Z7046,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,Z7268,(R u65 Z25 65)⟩,⟨(R u7 Z1143 7),Z5268,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2070 104),Z5726,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6580,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4405 u93 93) u117 117),(R (R Z7466 u52 52) u80 80),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),Z5476,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R (R Z5827 u63 63) u127 127),Z2244,Z2244⟩,⟨(R Z3123 u122 122),(R (R Z6779 u80 80) u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z586 76),Z4654,(R Z7689 u28 28),(R u76 Z586 76)⟩,⟨(R u1 Z1672 1),(R Z5553 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2391 126),Z6060,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,Z6913,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R Z5150 u84 84),(R Z7832 u52 52),(R u1 Z823 1)⟩,⟨Z1833,(R Z5634 u117 117),Z1833,Z1833⟩,⟨Z2662,(R (R Z6344 u52 52) u80 80),Z2662,Z2662⟩,⟨Z3663,(R Z7097 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4150 u84 84),(R Z7316 u82 82),(R u1 Z41 1)⟩,⟨Z1182,(R Z5299 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5750,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2938 57),Z6660,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z334,(R (R Z4466 u63 63) u127 127),(R (R Z7528 u28 28) u82 82),Z334⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5498 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2275 76),(R Z5857 u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3202 126),(R Z6802 u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z618,(R Z4712 u117 117),Z7727,Z618⟩,⟨Z1726,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1726,Z1726⟩,⟨Z2467,Z6136,Z2467,Z2467⟩,⟨Z3505,(R Z6940 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z932,(R Z5185 u84 84),Z932,Z932⟩,⟨(R u104 Z1863 104),Z5653,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2715 u84 84),Z6407,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3733,Z7138,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4240 u117 117),(R Z7375 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1212,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1212,Z1212⟩,⟨Z2173,Z5772,Z2173,Z2173⟩,⟨(R u121 Z2963 121),Z6720,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u117 117),Z7584,(R u65 Z415 65)⟩,⟨Z1554,(R (R Z5517 u93 93) u117 117),Z1554,Z1554⟩,⟨Z2304,Z5930,Z2304,Z2304⟩,⟨Z3323,(R Z6837 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u14 Z669 14),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z7750 u28 28),(R u14 Z669 14)⟩,⟨Z1756,Z5599,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6212,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z6989,Z3574,Z3574⟩⟩,⟨⟨Z1044,(R Z5222 u93 93),Z1044,Z1044⟩,⟨(R (R Z1920 u103 103) u117 117),Z5678,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u62 Z2780 62),Z6472,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z7172 u52 52),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3839,(R Z7238 u28 28),(R u1 Z12 1)⟩,⟨Z1105,(R (R Z5246 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u104 Z1966 104),Z5711,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2837,(R Z6537 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z247,Z4360,(R Z7440 u80 80),Z247⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5461,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2222,(R (R Z5801 u63 63) u127 127),Z2222,Z2222⟩,⟨(R (R Z3092 u52 52) u64 64),Z6751,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4614,(R Z7616 u52 52),(R u76 Z523 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5540 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6028,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3382,(R Z6872 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R Z5125 u84 84),Z7804,(R u71 Z749 71)⟩,⟨Z1794,Z5620,Z1794,Z1794⟩,⟨(R Z2635 u52 52),(R (R Z6296 u80 80) u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3635,Z7059,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,Z7275,(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),Z5275,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2076 104),Z5732,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2911,(R Z6596 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4418 u63 63) u93 93) u127 127),(R (R Z7472 u52 52) u80 80),(R u7 Z316 7)⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨Z2250,(R Z5832 u117 117),Z2250,Z2250⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6784 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4671 u63 63) u127 127),(R (R Z7695 u28 28) u52 52),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u63 63),Z6080,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R Z6922 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R Z5158 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5639 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2693,(R Z6359 u82 82),Z2693,Z2693⟩,⟨Z3671,(R Z7105 u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4171 u84 84),(R Z7333 u28 28),(R u65 Z62 65)⟩,⟨Z1194,(R Z5307 u117 117),Z1194,Z1194⟩,⟨(R u121 Z2123 121),Z5755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),(R Z6696 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4478,(R Z7542 u82 82),(R u7 Z339 7)⟩,⟨Z1459,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨Z2279,(R (R Z5862 u63 63) u127 127),Z2279,Z2279⟩,⟨(R u126 Z3302 126),Z6811,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4722,(R Z7735 u28 28),(R (R Z649 u78 78) u93 93)⟩,⟨Z1739,(R Z5584 u93 93),Z1739,Z1739⟩,⟨(R (R Z2480 u40 40) u64 64),Z6160,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3521,Z6959,Z3521,Z3521⟩⟩,⟨⟨Z942,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z942,Z942⟩,⟨Z1873,(R Z5659 u117 117),Z1873,Z1873⟩,⟨Z2722,Z6420,Z2722,Z2722⟩,⟨Z3739,Z7149,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4252 u63 63) u127 127),(R (R Z7398 u80 80) u82 82),Z160⟩,⟨Z1224,Z5441,Z1224,Z1224⟩,⟨(R Z2183 u122 122),Z5777,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6725,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4554,(R Z7590 u28 28),(R u65 Z430 65)⟩,⟨Z1574,(R Z5521 u93 93),Z1574,Z1574⟩,⟨Z2313,Z5960,Z2313,Z2313⟩,⟨Z3333,(R Z6844 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z678 14),(R Z5099 u84 84),(R Z7756 u28 28),(R u14 Z678 14)⟩,⟨Z1760,(R Z5604 u117 117),Z1760,Z1760⟩,⟨Z2566,Z6232,Z2566,Z2566⟩,⟨Z3593,Z7002,Z3593,Z3593⟩⟩,⟨⟨(R Z1072 u117 117),(R Z5227 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1924,Z5684,Z1924,Z1924⟩,⟨(R u62 Z2787 62),Z6492,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3783,Z7181,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7248 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5258,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1992 7),Z5715,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6553 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4368 u63 63) u127 127),(R (R Z7449 u28 28) u80 80),Z270⟩,⟨Z1352,Z5466,Z1352,Z1352⟩,⟨Z2236,(R (R Z5810 u63 63) u127 127),Z2236,Z2236⟩,⟨Z3105,Z6757,Z3105,Z3105⟩⟩,⟨⟨Z538,Z4624,(R Z7645 u28 28),Z538⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5544 u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2365 62),(R Z6043 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z6883 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z772 14),(R Z5132 u84 84),Z7819,(R u14 Z772 14)⟩,⟨(R Z1814 u103 103),(R (R Z5624 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2646,(R Z6308 u80 80),Z2646,Z2646⟩,⟨Z3647,Z7067,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3903 u84 84),(R (R Z7293 u80 80) u82 82),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R (R Z5284 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5739 u117 117),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z2917,Z6616,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z320 71),Z4432,(R Z7494 u82 82),(R u71 Z320 71)⟩,⟨Z1391,Z5485,Z1391,Z1391⟩,⟨Z2259,(R (R Z5837 u63 63) u127 127),Z2259,Z2259⟩,⟨(R u62 Z3191 62),(R Z6789 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4691 u63 63) u127 127),Z7708,(R (R u76 Z597 76) u80 80)⟩,⟨(R u65 Z1700 65),(R Z5566 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6104,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3471,Z6928,Z3471,Z3471⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5168 u84 84) u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u104 Z1850 104),Z5645,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2698,(R Z6368 u82 82),Z2698,Z2698⟩,⟨Z3677,(R Z7116 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4180 u84 84),(R Z7353 u28 28),(R u65 Z68 65)⟩,⟨Z1199,(R (R Z5311 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2151,Z5759,Z2151,Z2151⟩,⟨(R u121 Z2955 121),(R Z6712 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4500 u117 117),(R Z7551 u82 82),(R u71 Z363 71)⟩,⟨Z1472,(R Z5509 u93 93),Z1472,Z1472⟩,⟨(R u76 Z2284 76),(R Z5869 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3306 126),Z6818,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4730 u63 63) u127 127),(R Z7740 u28 28),(R u14 Z654 14)⟩,⟨Z1744,Z5588,Z1744,Z1744⟩,⟨(R u104 Z2491 104),(R Z6180 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3531,Z6964,Z3531,Z3531⟩⟩,⟨⟨(R Z967 u84 84),(R Z5208 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,Z5664,Z1885,Z1885⟩,⟨Z2731,Z6440,Z2731,Z2731⟩,⟨Z3757,Z7155,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4320,(R Z7412 u80 80),(R Z166 u12 12)⟩,⟨(R Z1231 u84 84),Z5445,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2188 u122 122),(R Z5784 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3022 57),Z6731,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4570,(R (R Z7595 u28 28) u52 52),(R u76 Z470 76)⟩,⟨(R Z1600 u93 93),(R Z5526 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2330,(R Z5976 u82 82),Z2330,Z2330⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5105 u84 84) u93 93),(R Z7765 u28 28),(R u7 Z713 7)⟩,⟨Z1764,Z5608,Z1764,Z1764⟩,⟨Z2585,Z6245,Z2585,Z2585⟩,⟨Z3610,Z7012,Z3610,Z3610⟩⟩,⟨⟨Z1076,(R Z5233 u93 93),Z1076,Z1076⟩,⟨(R Z1948 u40 40),Z5691,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2809 126),Z6504,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3806,(R Z7195 u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z7254 u28 28),(R u65 Z20 65)⟩,⟨(R u7 Z1135 7),(R Z5264 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z5719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z6564 u28 28) u52 52),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z296,(R Z4384 u93 93),(R Z7454 u80 80),Z296⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨Z2240,(R Z5819 u117 117),Z2240,Z2240⟩,⟨(R Z3118 u122 122),(R Z6764 u80 80),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z576 76),Z4642,Z7660,(R u76 Z576 76)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5548 u93 93),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2380 126),Z6051,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R Z5142 u84 84),Z7827,(R u1 Z814 1)⟩,⟨Z1818,Z5630,Z1818,Z1818⟩,⟨Z2656,(R Z6324 u80 80),Z2656,Z2656⟩,⟨Z3654,(R Z7075 u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3967,(R Z7298 u80 80),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R (R Z5291 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z5745,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2923 104),Z6632,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u71 Z327 71),Z4448,(R Z7515 u82 82),(R u71 Z327 71)⟩,⟨(R u90 Z1424 90),Z5489,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2270,(R Z5847 u117 117),Z2270,Z2270⟩,⟨(R u126 Z3195 126),(R (R Z6796 u28 28) u82 82),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u14 Z605 14),Z4702,Z7714,(R u14 Z605 14)⟩,⟨Z1706,(R (R Z5573 u93 93) u117 117),Z1706,Z1706⟩,⟨(R (R Z2453 u103 103) u127 127),Z6120,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3498,(R Z6935 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z917,(R (R Z5174 u84 84) u117 117),Z917,Z917⟩,⟨(R u104 Z1856 104),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2706,(R Z6392 u82 82),Z2706,Z2706⟩,⟨Z3712,(R Z7129 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7361 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1205,(R Z5423 u93 93),Z1205,Z1205⟩,⟨Z2161,Z5768,Z2161,Z2161⟩,⟨(R u121 Z2959 121),(R Z6716 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4516,Z7577,(R u104 (R u71 Z370 71) 104)⟩,⟨(R u62 Z1515 62),(R Z5513 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2289,Z5886,Z2289,Z2289⟩,⟨Z3319,Z6832,Z3319,Z3319⟩⟩,⟨⟨(R u14 Z660 14),(R Z5060 u84 84),(R Z7745 u28 28),(R u14 Z660 14)⟩,⟨Z1752,(R Z5594 u117 117),Z1752,Z1752⟩,⟨(R u57 Z2512 57),(R Z6196 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R Z6972 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z976,Z5215,Z976,Z976⟩,⟨Z1895,(R (R Z5671 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2740,(R Z6456 u28 28),Z2740,Z2740⟩,⟨Z3761,(R Z7161 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4334,(R Z7417 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5451,Z1235,Z1235⟩,⟨Z2198,(R Z5792 u117 117),Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z6741,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4587 u63 63) u127 127),(R Z7603 u52 52),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1604 u127 127),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2344,(R Z5992 u28 28),Z2344,Z2344⟩,⟨Z3357,Z6860,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5112 u84 84) u93 93),Z7769,(R u7 Z720 7)⟩,⟨Z1770,Z5612,Z1770,Z1770⟩,⟨(R (R Z2608 u82 82) u122 122),Z6260,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3615,Z7031,Z3615,Z3615⟩⟩,⟨⟨Z1080,Z5237,Z1080,Z1080⟩,⟨(R u104 Z1952 104),(R (R Z5701 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2816 126),Z6519,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3826,(R Z7208 u82 82),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,Z7220,(R u1 Z6 1)⟩,⟨Z1098,(R Z5243 u117 117),Z1098,Z1098⟩,⟨(R u104 Z1962 104),(R (R Z5707 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2829,(R Z6533 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4348,(R Z7427 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z5456,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,(R Z5798 u117 117),Z2213,Z2213⟩,⟨(R u121 Z3060 121),Z6747,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z516 u12 12),Z4603,Z7612,(R Z516 u12 12)⟩,⟨Z1614,(R Z5537 u93 93),Z1614,Z1614⟩,⟨(R u62 Z2351 62),Z6016,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z6867 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),(R Z5119 u84 84),Z7800,(R u71 Z745 71)⟩,⟨Z1790,Z5617,Z1790,Z1790⟩,⟨Z2631,Z6284,Z2631,Z2631⟩,⟨Z3620,(R Z7051 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7270 u52 52),(R u65 Z26 65)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2071 104),(R Z5728 u117 117),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z6588,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4406 u93 93) u117 117),(R Z7468 u80 80),(R u7 Z305 7)⟩,⟨Z1372,Z5478,Z1372,Z1372⟩,⟨Z2245,(R Z5828 u117 117),Z2245,Z2245⟩,⟨Z3124,(R Z6780 u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z587 76),(R Z4660 u117 117),(R Z7690 u28 28),(R u76 Z587 76)⟩,⟨(R u1 Z1674 1),(R Z5556 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨Z3451,(R Z6915 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z825 1),(R Z5151 u84 84),(R Z7838 u52 52),(R u1 Z825 1)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5635,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2663,(R Z6348 u80 80),Z2663,Z2663⟩,⟨Z3665,Z7099,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4154 u84 84),(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨Z1183,Z5301,Z1183,Z1183⟩,⟨(R u121 Z2117 121),(R (R Z5751 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4467 u63 63) u127 127),(R (R (R Z7529 u28 28) u52 52) u82 82),(R u7 Z335 7)⟩,⟨(R u90 Z1433 90),Z5501,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2276,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2276,Z2276⟩,⟨(R u126 Z3207 126),Z6806,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,(R Z4716 u117 117),(R Z7728 u52 52),Z625⟩,⟨Z1729,(R (R Z5581 u93 93) u117 117),Z1729,Z1729⟩,⟨(R (R Z2475 u40 40) u64 64),Z6144,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3506,(R Z6946 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z938,(R (R (R Z5186 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨Z1864,Z5654,Z1864,Z1864⟩,⟨(R Z2716 u84 84),Z6408,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3735,(R Z7143 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4244,Z7379,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1217,Z5431,Z1217,Z1217⟩,⟨Z2175,(R (R Z5773 u63 63) u127 127),Z2175,Z2175⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6721 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4546,Z7585,(R u65 Z418 65)⟩,⟨Z1558,(R Z5518 u93 93),Z1558,Z1558⟩,⟨Z2306,Z5942,Z2306,Z2306⟩,⟨Z3324,(R Z6839 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u14 Z675 14),(R Z5089 u84 84),(R Z7751 u28 28),(R u14 Z675 14)⟩,⟨Z1757,Z5600,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6220,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R Z6992 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z1046,(R Z5223 u93 93),Z1046,Z1046⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z5679 u63 63) u127 127),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u62 Z2781 62),Z6480,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,Z7175,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3841,Z7241,(R u1 Z13 1)⟩,⟨Z1118,Z5247,Z1118,Z1118⟩,⟨Z1968,Z5712,Z1968,Z1968⟩,⟨Z2848,(R Z6539 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z259,Z4362,(R (R Z7444 u28 28) u80 80),Z259⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5462,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2223,(R Z5803 u117 117),Z2223,Z2223⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6753,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4618 u63 63) u127 127),Z7627,(R u76 Z525 76)⟩,⟨Z1637,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1637,Z1637⟩,⟨(R u62 Z2360 62),Z6032,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z6878,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5126 u63 63) u84 84) u127 127),Z7812,(R u71 Z751 71)⟩,⟨Z1799,(R Z5621 u117 117),Z1799,Z1799⟩,⟨(R Z2637 u52 52),(R Z6299 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3642,Z7060,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R Z7276 u52 52),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),(R (R Z5276 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5734 u117 117),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R u104 Z2912 104),Z6600,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7473 u80 80),(R u7 Z317 7)⟩,⟨Z1384,Z5482,Z1384,Z1384⟩,⟨Z2253,(R Z5833 u117 117),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6785 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4672 u63 63) u127 127),Z7701,(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1694 65),(R Z5563 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u63 63),Z6092,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3458,Z6923,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5161 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1845 104),Z5640,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2694,(R Z6360 u82 82),Z2694,Z2694⟩,⟨Z3672,Z7106,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4172 u84 84),Z7337,(R u65 Z63 65)⟩,⟨Z1195,(R Z5308 u117 117),Z1195,Z1195⟩,⟨(R u121 Z2126 121),Z5756,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6700,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4486,(R Z7546 u82 82),(R u7 Z340 7)⟩,⟨Z1461,Z5506,Z1461,Z1461⟩,⟨(R u76 Z2281 76),(R Z5864 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3303 126),Z6812,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4726 u63 63) u127 127),(R Z7737 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨Z1740,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1740,Z1740⟩,⟨(R u104 Z2482 104),Z6168,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3522,(R Z6961 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z943,(R Z5190 u84 84),Z943,Z943⟩,⟨Z1874,Z5661,Z1874,Z1874⟩,⟨Z2723,Z6424,Z2723,Z2723⟩,⟨Z3741,(R Z7150 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4313 u93 93),(R (R Z7400 u80 80) u82 82),(R Z162 u12 12)⟩,⟨Z1228,(R (R Z5442 u63 63) u127 127),Z1228,Z1228⟩,⟨(R Z2185 u122 122),(R (R Z5778 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,Z6727,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4560,(R Z7591 u28 28),(R u65 Z431 65)⟩,⟨(R Z1577 u63 63),(R Z5522 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2316,Z5964,Z2316,Z2316⟩,⟨Z3335,(R Z6845 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z705,(R Z5100 u84 84),(R (R Z7757 u28 28) u52 52),Z705⟩,⟨Z1761,Z5605,Z1761,Z1761⟩,⟨(R Z2581 u52 52),(R Z6236 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3595,Z7006,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5228 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1931,Z5685,Z1931,Z1931⟩,⟨(R u62 Z2789 62),(R Z6496 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3784,(R Z7189 u80 80),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7249 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5259,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6556 u28 28),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z292,(R Z4369 u93 93),(R (R Z7450 u28 28) u80 80),Z292⟩,⟨Z1353,Z5467,Z1353,Z1353⟩,⟨Z2237,(R Z5812 u117 117),Z2237,Z2237⟩,⟨Z3114,Z6760,Z3114,Z3114⟩⟩,⟨⟨Z545,Z4632,(R Z7646 u28 28),Z545⟩,⟨(R Z1654 u94 94),(R Z5545 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6044 u80 80),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3390,(R Z6891 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z774 14),(R Z5136 u84 84),Z7820,(R u14 Z774 14)⟩,⟨Z1815,Z5625,Z1815,Z1815⟩,⟨Z2647,(R (R Z6312 u28 28) u80 80),Z2647,Z2647⟩,⟨Z3649,(R Z7069 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3907,(R Z7294 u80 80),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R Z5288 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z5740,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u104 Z2920 104),Z6620,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4434,(R Z7497 u82 82),(R u71 Z321 71)⟩,⟨Z1393,Z5486,Z1393,Z1393⟩,⟨(R Z2264 u12 12),(R Z5839 u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 Z3192 62),(R Z6790 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4692 u63 63) u127 127),Z7709,(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z5568 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2449 u103 103),Z6108,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3472,Z6931,Z3472,Z3472⟩⟩,⟨⟨Z868,(R Z5170 u84 84),Z868,Z868⟩,⟨(R u104 Z1851 104),(R (R Z5646 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,(R Z6372 u82 82),Z2700,Z2700⟩,⟨Z3707,Z7120,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4182 u84 84),(R Z7354 u28 28),(R u65 Z70 65)⟩,⟨Z1200,(R (R Z5312 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2157,(R (R Z5760 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4510 u63 63) u127 127),(R Z7561 u82 82),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u62 Z1504 62),(R Z5510 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u76 Z2286 76),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3315 u127 127),Z6822,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4731 u63 63) u127 127),(R Z7741 u28 28),(R u14 Z655 14)⟩,⟨Z1746,Z5589,Z1746,Z1746⟩,⟨(R u104 Z2497 104),Z6184,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3534,Z6965,Z3534,Z3534⟩⟩,⟨⟨(R Z968 u84 84),Z5209,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,Z5665,Z1888,Z1888⟩,⟨Z2732,(R Z6444 u52 52),Z2732,Z2732⟩,⟨Z3758,(R Z7156 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4324,(R (R Z7413 u28 28) u80 80),(R u76 Z182 76)⟩,⟨Z1232,Z5446,Z1232,Z1232⟩,⟨Z2189,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z6733 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4576 u117 117),(R Z7596 u28 28),(R u90 Z476 90)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5528 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2334,Z5980,Z2334,Z2334⟩,⟨Z3352,Z6856,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5107 u84 84) u93 93),(R (R Z7766 u28 28) u52 52),(R u7 Z714 7)⟩,⟨Z1765,Z5609,Z1765,Z1765⟩,⟨(R Z2586 u52 52),Z6248,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3611,(R Z7014 u52 52),Z3611,Z3611⟩⟩,⟨⟨Z1077,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1077,Z1077⟩,⟨Z1949,(R (R Z5692 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u126 Z2812 126),Z6508,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3823,(R Z7198 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R (R Z7255 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z5265,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2067 104),Z5722,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2878,(R Z6568 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z297 u78 78),(R Z4386 u93 93),(R Z7461 u80 80),(R Z297 u78 78)⟩,⟨Z1360,(R (R Z5472 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2241,Z5821,Z2241,Z2241⟩,⟨(R Z3119 u122 122),(R Z6769 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4646 u63 63) u127 127),Z7663,(R u76 Z580 76)⟩,⟨Z1659,(R Z5549 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z6052,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3427,Z6898,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),(R Z5146 u84 84),(R Z7828 u52 52),(R u1 Z817 1)⟩,⟨Z1820,(R (R Z5631 u63 63) u127 127),Z1820,Z1820⟩,⟨Z2658,(R Z6328 u80 80),Z2658,Z2658⟩,⟨Z3656,(R Z7079 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4122 u84 84),(R Z7300 u80 80),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),Z5292,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z5747 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u104 Z2924 104),Z6644,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4453 u117 117),(R Z7518 u82 82),(R u71 Z328 71)⟩,⟨(R u76 Z1426 76),(R Z5490 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2271,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2271,Z2271⟩,⟨(R u126 Z3197 126),(R Z6798 u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4706 u63 63) u127 127),Z7715,(R u14 Z606 14)⟩,⟨Z1712,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨Z2454,Z6124,Z2454,Z2454⟩,⟨Z3500,(R (R Z6936 u28 28) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z919,(R (R (R Z5177 u63 63) u84 84) u127 127),Z919,Z919⟩,⟨(R u104 Z1857 104),Z5650,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2709,(R (R Z6396 u52 52) u82 82),Z2709,Z2709⟩,⟨Z3713,(R Z7130 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7363,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1206,(R Z5426 u93 93),Z1206,Z1206⟩,⟨Z2162,Z5769,Z2162,Z2162⟩,⟨(R u121 Z2960 121),(R Z6717 u82 82),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z387,Z4518,(R Z7578 u28 28),Z387⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5514 u93 93),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2295,Z5890,Z2295,Z2295⟩,⟨Z3320,Z6833,Z3320,Z3320⟩⟩,⟨⟨(R u14 Z663 14),(R Z5068 u84 84),(R (R Z7746 u28 28) u52 52),(R u14 Z663 14)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z6200,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3548,Z6976,Z3548,Z3548⟩⟩,⟨⟨Z982,Z5219,Z982,Z982⟩,⟨Z1897,Z5673,Z1897,Z1897⟩,⟨Z2772,Z6460,Z2772,Z2772⟩,⟨Z3762,Z7167,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4336,(R Z7419 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z5452,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z5794,Z2200,Z2200⟩,⟨(R u121 Z3047 121),Z6742,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4588 u63 63) u127 127),Z7604,(R u90 Z486 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5532 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨Z3359,(R Z6861 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5113 u84 84) u93 93),Z7773,(R u7 Z722 7)⟩,⟨Z1771,(R Z5613 u117 117),Z1771,Z1771⟩,⟨(R (R Z2611 u82 82) u122 122),Z6264,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3616,(R Z7032 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z1082,Z5238,Z1082,Z1082⟩,⟨(R u104 Z1953 104),(R Z5703 u117 117),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 Z2818 126),Z6520,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3827,(R Z7211 u82 82),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,Z7223,(R u1 Z7 1)⟩,⟨Z1100,Z5244,Z1100,Z1100⟩,⟨(R u104 Z1963 104),Z5708,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2831,(R Z6535 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4352,(R Z7436 u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1317 90),Z5457,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,Z5799,Z2217,Z2217⟩,⟨(R Z3069 u127 127),(R Z6749 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4608 u117 117),Z7614,(R Z518 u12 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5538 u93 93) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2354 62),Z6020,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z6868,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),(R Z5120 u84 84),(R Z7801 u52 52),(R u71 Z746 71)⟩,⟨Z1791,Z5618,Z1791,Z1791⟩,⟨Z2632,(R Z6288 u52 52),Z2632,Z2632⟩,⟨Z3632,Z7056,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,Z7272,(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),Z5271,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2072 104),Z5730,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),Z6589,(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4408 u93 93) u117 117),(R Z7470 u80 80),(R u7 Z314 7)⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨Z2247,Z5830,Z2247,Z2247⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6782 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),Z4666,(R Z7693 u28 28),(R u76 Z588 76)⟩,⟨(R u1 Z1675 1),(R Z5557 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2402,Z6072,Z2402,Z2402⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5153 u84 84) u117 117),(R Z7849 u52 52),(R u1 Z827 1)⟩,⟨(R Z1842 u52 52),Z5636,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2664,(R Z6352 u82 82),Z2664,Z2664⟩,⟨Z3668,Z7100,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4162 u84 84),Z7325,(R u1 Z44 1)⟩,⟨Z1187,(R (R Z5302 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u121 Z2119 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),(R Z6668 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4468 u63 63) u127 127),(R (R Z7530 u28 28) u82 82),(R u7 Z336 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5502 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u76 Z2277 76),Z5860,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6808 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7733 u28 28),(R (R Z646 u78 78) u93 93)⟩,⟨Z1734,(R (R Z5582 u93 93) u117 117),Z1734,Z1734⟩,⟨(R Z2477 u64 64),Z6148,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3517,(R Z6948 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z940,(R (R Z5187 u84 84) u117 117),Z940,Z940⟩,⟨Z1868,Z5655,Z1868,Z1868⟩,⟨(R Z2717 u84 84),(R Z6412 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3737,Z7145,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4248,Z7384,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,Z5433,Z1222,Z1222⟩,⟨Z2177,(R Z5775 u117 117),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6723,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4550 u63 63) u127 127),(R Z7588 u28 28),(R u65 Z424 65)⟩,⟨Z1564,(R Z5519 u93 93),Z1564,Z1564⟩,⟨Z2308,Z5950,Z2308,Z2308⟩,⟨Z3325,(R Z6840 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z676 14),(R Z5092 u84 84),(R (R Z7752 u28 28) u52 52),(R u14 Z676 14)⟩,⟨Z1758,Z5601,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6224,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z6994 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z1047,(R Z5224 u93 93),Z1047,Z1047⟩,⟨(R Z1922 u117 117),Z5681,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2783 62),Z6484,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3780,(R Z7178 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7244,(R u1 Z14 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5254 u117 117),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1975,(R Z5713 u117 117),Z1975,Z1975⟩,⟨(R Z2849 u63 63),(R Z6544 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4366 u63 63) u127 127),(R (R Z7445 u28 28) u80 80),(R u14 Z261 14)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5463 u63 63) u127 127),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2224,(R (R Z5806 u63 63) u127 127),Z2224,Z2224⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6754 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4619 u63 63) u127 127),(R Z7628 u52 52),(R u76 Z526 76)⟩,⟨Z1641,(R Z5542 u93 93),Z1641,Z1641⟩,⟨(R u62 Z2362 62),Z6036,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z6879 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z754 u80 80),(R Z5127 u84 84),(R Z7813 u52 52),(R Z754 u80 80)⟩,⟨Z1805,Z5622,Z1805,Z1805⟩,⟨Z2642,(R Z6300 u80 80),Z2642,Z2642⟩,⟨Z3644,Z7064,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,Z7287,(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),Z5278,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5735,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R u104 Z2914 104),Z6604,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7483 u80 80),(R u71 Z318 71)⟩,⟨Z1389,Z5483,Z1389,Z1389⟩,⟨Z2254,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2254,Z2254⟩,⟨(R u62 Z3181 62),(R Z6786 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4674,Z7704,(R (R u76 Z595 76) u80 80)⟩,⟨(R u65 Z1695 65),(R Z5564 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2428,(R Z6096 u52 52),Z2428,Z2428⟩,⟨Z3469,Z6925,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R Z5163 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1847,(R (R Z5642 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2695,(R (R Z6364 u28 28) u82 82),Z2695,Z2695⟩,⟨Z3674,Z7110,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4176 u84 84) u117 117),Z7339,(R u65 Z65 65)⟩,⟨Z1197,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R Z5757 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z6704 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4490,(R Z7548 u82 82),(R u7 Z342 7)⟩,⟨Z1469,(R (R Z5507 u63 63) u127 127),Z1469,Z1469⟩,⟨Z2282,Z5866,Z2282,Z2282⟩,⟨(R u126 Z3304 126),Z6814,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4727 u63 63) u127 127),(R Z7738 u28 28),(R Z651 u93 93)⟩,⟨Z1741,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1741,Z1741⟩,⟨(R u104 Z2485 104),Z6172,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3524,Z6962,Z3524,Z3524⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R (R Z5662 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2726,Z6428,Z2726,Z2726⟩,⟨Z3754,Z7151,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4316 u93 93),(R (R Z7402 u80 80) u82 82),(R Z163 u12 12)⟩,⟨(R Z1229 u84 84),Z5443,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2186 u122 122),Z5781,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),Z6728,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4562,(R Z7593 u28 28),Z440⟩,⟨(R Z1578 u63 63),(R Z5524 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2318,Z5968,Z2318,Z2318⟩,⟨Z3337,(R (R Z6846 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z7763 u28 28),(R u7 Z707 7)⟩,⟨Z1762,Z5606,Z1762,Z1762⟩,⟨(R Z2582 u52 52),(R Z6240 u82 82),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3596,(R Z7007 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5229 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1934,(R (R Z5686 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u62 Z2790 62),Z6497,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3786,(R (R Z7192 u28 28) u80 80),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7250 u28 28),(R u1 Z18 1)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5717,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6560 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4372 u93 93),(R (R (R Z7451 u28 28) u52 52) u80 80),(R Z294 u78 78)⟩,⟨Z1355,Z5468,Z1355,Z1355⟩,⟨Z2238,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2238,Z2238⟩,⟨Z3116,Z6761,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z574 76),(R Z4633 u117 117),(R Z7648 u28 28),(R u76 Z574 76)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5546 u93 93),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6048 u82 82),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z7821 u52 52),(R Z783 u12 12)⟩,⟨(R Z1816 u103 103),Z5626,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2649,(R Z6316 u80 80),Z2649,Z2649⟩,⟨Z3651,(R (R Z7072 u28 28) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3939,(R Z7295 u80 80),Z35⟩,⟨(R u71 Z1169 71),Z5289,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨(R u104 Z2921 104),(R Z6624 u52 52),(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u71 Z324 71),Z4440,(R (R Z7512 u28 28) u82 82),(R u71 Z324 71)⟩,⟨(R u90 Z1421 90),(R (R Z5487 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2267 u12 12),(R (R Z5842 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 Z3193 62),(R (R Z6791 u52 52) u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z599,(R Z4696 u117 117),(R Z7710 u52 52),Z599⟩,⟨(R u65 Z1703 65),(R Z5570 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6112 u80 80),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3488,(R (R Z6932 u80 80) u82 82),Z3488,Z3488⟩⟩,⟨⟨Z877,(R (R (R Z5171 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1852,(R Z5647 u117 117),Z1852,Z1852⟩,⟨Z2703,(R Z6376 u82 82),Z2703,Z2703⟩,⟨Z3708,Z7121,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,(R Z4183 u84 84),(R Z7358 u28 28),Z88⟩,⟨Z1201,(R Z5418 u93 93),Z1201,Z1201⟩,⟨Z2159,Z5766,Z2159,Z2159⟩,⟨(R u121 Z2957 121),Z6714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4512 u63 63) u127 127),(R Z7568 u28 28),(R u71 Z366 71)⟩,⟨(R u62 Z1509 62),(R Z5511 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2287 76),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,(R Z6829 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4732 u63 63) u127 127),(R Z7742 u28 28),(R u14 Z656 14)⟩,⟨Z1749,Z5591,Z1749,Z1749⟩,⟨(R Z2503 u80 80),Z6188,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3545,Z6968,Z3545,Z3545⟩⟩,⟨⟨Z971,Z5211,Z971,Z971⟩,⟨Z1893,Z5666,Z1893,Z1893⟩,⟨Z2735,Z6448,Z2735,Z2735⟩,⟨Z3759,Z7157,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4328,(R Z7415 u80 80),(R Z190 u84 84)⟩,⟨(R Z1233 u84 84),Z5447,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2194,(R (R Z5787 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z3033 57),Z6735,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4582,Z7598,(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5529 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2336,Z5984,Z2336,Z2336⟩,⟨Z3353,Z6857,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5110 u84 84) u93 93),(R Z7767 u28 28),(R u7 Z716 7)⟩,⟨Z1767,Z5610,Z1767,Z1767⟩,⟨Z2598,Z6252,Z2598,Z2598⟩,⟨Z3613,Z7018,Z3613,Z3613⟩⟩,⟨⟨Z1078,Z5235,Z1078,Z1078⟩,⟨(R Z1950 u40 40),Z5696,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2813 126),Z6512,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3824,(R (R Z7200 u52 52) u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7256 u28 28),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2068 104),Z5723,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2882,Z6572,Z2882,Z2882⟩⟩,⟨⟨(R Z298 u78 78),(R Z4392 u93 93),(R Z7464 u80 80),(R Z298 u78 78)⟩,⟨Z1361,Z5473,Z1361,Z1361⟩,⟨Z2242,(R (R Z5822 u63 63) u127 127),Z2242,Z2242⟩,⟨(R Z3120 u122 122),Z6772,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4647 u63 63) u127 127),Z7667,(R u76 Z581 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),Z6056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z6899 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z7830 u52 52),(R u1 Z819 1)⟩,⟨Z1822,Z5632,Z1822,Z1822⟩,⟨Z2660,(R Z6336 u80 80),Z2660,Z2660⟩,⟨Z3658,(R (R Z7080 u52 52) u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4132 u84 84),(R Z7303 u80 80),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z5294 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5748 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2926,(R Z6648 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u71 Z330 71),(R Z4456 u117 117),(R (R Z7522 u28 28) u82 82),(R u71 Z330 71)⟩,⟨Z1427,Z5492,Z1427,Z1427⟩,⟨(R u76 Z2272 76),(R (R Z5852 u63 63) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3198 126),(R Z6799 u82 82),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4707 u63 63) u127 127),(R Z7716 u52 52),(R u14 Z609 14)⟩,⟨Z1723,(R (R Z5577 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2458,Z6128,Z2458,Z2458⟩,⟨Z3501,(R Z6937 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z922,(R Z5178 u84 84),Z922,Z922⟩,⟨(R u104 Z1861 104),(R (R Z5651 u63 63) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2713,(R Z6400 u82 82),Z2713,Z2713⟩,⟨Z3716,(R Z7133 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4204,Z7367,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1207,(R (R Z5427 u93 93) u117 117),Z1207,Z1207⟩,⟨Z2164,(R Z5770 u117 117),Z2164,Z2164⟩,⟨(R u121 Z2961 121),Z6718,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4530,Z7581,(R u1 Z389 1)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5515 u93 93),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2297,Z5902,Z2297,Z2297⟩,⟨Z3321,Z6835,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z5069 u84 84) u117 117),(R Z7747 u28 28),(R u14 Z664 14)⟩,⟨Z1754,(R (R Z5597 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u121 Z2535 121),Z6204,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,Z6978,Z3550,Z3550⟩⟩,⟨⟨Z1023,Z5220,Z1023,Z1023⟩,⟨Z1902,Z5674,Z1902,Z1902⟩,⟨(R u62 Z2774 62),Z6464,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3763,(R Z7168 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4340,(R Z7420 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5453 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2206,(R (R Z5795 u63 63) u127 127),Z2206,Z2206⟩,⟨(R u121 Z3048 121),Z6744,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4590,Z7605,Z493⟩,⟨Z1606,(R Z5533 u93 93),Z1606,Z1606⟩,⟨Z2346,Z6000,Z2346,Z2346⟩,⟨Z3372,Z6863,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z7778,(R u7 Z723 7)⟩,⟨Z1773,Z5614,Z1773,Z1773⟩,⟨(R (R Z2612 u82 82) u122 122),Z6268,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3617,(R Z7034 u52 52),Z3617,Z3617⟩⟩,⟨⟨Z1086,Z5239,Z1086,Z1086⟩,⟨(R u104 Z1954 104),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2825,Z6524,Z2825,Z2825⟩,⟨Z3828,Z7216,Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36803 ok36803)
