import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s18688 : Store4 := (node (node (node (node (node (node (lf 141841429315594) (lf 131956697071716) (lf 141841429315594) (lf 141841429315594)) (lf 4228309015) (lf 131407411994799) (lf 6641602569237720039448)) (node (node (lf 7600842271574581133446) (lf 1080980466318360660) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 125907840311491) (lf 3318163) (lf 7822194192156302082076)) (node (node (lf 120407194837147) (lf 107761535320076) (lf 120407194837147) (lf 120407194837147)) (lf 14966989007) (lf 3359063) (lf 981890283426283564)) (node (node (lf 123705863954589) (lf 8191246185913173721150) (lf 123705863954589) (lf 123705863954589)) (lf 1144036915530023070) (lf 1080963975187660854) (lf 1053947878135300150))) (node (node (node (lf 10000375941) (lf 981896881838325824) (lf 10000375941) (lf 10000375941)) (lf 2039961) (lf 2023635) (lf 112160387203096)) (node (node (lf 7748434236364146507923) (lf 136355146301526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 113263053914246) (lf 3293455) (lf 112160655638556)) (node (node (lf 1279039888305586188) (lf 7453367392674450538516) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 132506252353741) (lf 3441009) (lf 128654403878956)) (node (lf 15235113123) (lf 15772459235) (lf 16644104312) (lf 131954281152576))) (node (node (node (lf 1663115) (lf 8855464081656258527296) (lf 1663115) (lf 1663115)) (lf 1144019871287656622) (lf 3080313) (lf 918817891968155672)) (node (node (lf 99516339626117) (lf 1144046262049177700) (lf 99516339626117) (lf 99516339626117)) (lf 129206375243971) (lf 3162411) (lf 981901277468983324)) (node (node (lf 1302559) (lf 8191210135125922136086) (lf 1302559) (lf 1302559)) (lf 22817710148) (lf 83571943604235) (lf 125356405981236)) (node (lf 1053937981860438154) (lf 16577847527) (lf 123154362794070) (lf 15705145420))) (node (node (node (lf 7527046286980976582794) (lf 8486457149184428113996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 13356277955) (lf 1153061708313116862) (lf 9150539907251877609496)) (node (node (lf 6715326495144419672198) (lf 1654858) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 112713566560397) (lf 3522881) (lf 1144046257217339420)) (node (node (lf 12819095707) (lf 8781415875692177211418) (lf 12819095707) (lf 12819095707)) (lf 122060489244826) (lf 10469212171) (lf 139650057027636)) (node (lf 7583834157) (lf 130857656139946) (lf 1080990363466727526) (lf 16643981398)))) (node (node (node (node (lf 1335429) (lf 131956831289446) (lf 1335429) (lf 1335429)) (lf 16577388695) (lf 9372026984762366017710) (lf 1053936881005592600)) (node (node (lf 114359947894924) (lf 1080983771564343380) (lf 114359947894924) (lf 114359947894924)) (lf 125907840311429) (lf 3547567) (lf 8855211860285916020764)) (node (node (lf 8043492070650799079562) (lf 122055186694156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 16040714443) (lf 3440993) (lf 1080958476085690412)) (node (node (lf 106113677893777) (lf 108864805060676) (lf 106113677893777) (lf 106113677893777)) (lf 193520556818464) (lf 1138760) (lf 1026940574022533174))) (node (node (node (lf 1237127) (lf 1144030866470240320) (lf 1237127) (lf 1237127)) (lf 12953559197) (lf 1728691) (lf 123155503644696)) (node (node (lf 29139004497941) (lf 1035953273251348580) (lf 29139004497941) (lf 29139004497941)) (lf 1035941177349128326) (lf 3391773) (lf 125354795368476)) (node (node (lf 86322065875085) (lf 111060607123476) (lf 86322065875085) (lf 86322065875085)) (lf 1080987069898670284) (lf 3252619) (lf 128657491591212)) (node (lf 19596607532) (lf 15504007331) (lf 105562176553024) (lf 14227767368))) (node (node (node (lf 1207006483456303114) (lf 1080976068271767624) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 1144019320927797406) (lf 2097340) (lf 128653061586968)) (node (node (lf 6641530511650192507012) (lf 139654621642872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 129207314768067) (lf 3211569) (lf 9150539909450900865052)) (node (node (lf 6375612447) (lf 8191246163922941165590) (lf 6375612447) (lf 6375612447)) (lf 117112149942421) (lf 17046757387) (lf 17047126068)) (node (lf 368683) (lf 1892581) (lf 126458468032614) (lf 14631469140))) (node (node (node (lf 1187975) (lf 1026940575498928204) (lf 1187975) (lf 1187975)) (lf 13624729795) (lf 17249067233) (lf 1053965468308340760)) (node (node (lf 819742003734659206) (lf 7231790286609372577804) (lf 819742003734659206) (lf 819742003734659206)) (lf 112713499443340) (lf 3490121) (lf 1144013272941756460)) (node (node (lf 14966841503) (lf 111061009776666) (lf 14966841503) (lf 14966841503)) (lf 12913153249393488019486) (lf 1008900880973791243) (lf 8412724202890844700724)) (node (lf 12148170915) (lf 1957999) (lf 139654083960944) (lf 1917146)))) (node (node (node (node (lf 1597575) (lf 16644915320) (lf 1597575) (lf 1597575)) (lf 1499289) (lf 9372022478413690945710) (lf 810731500642664472)) (node (node (lf 10403094675) (lf 8855473099850629562452) (lf 10403094675) (lf 10403094675)) (lf 1026932878448541828) (lf 3260681) (lf 981883685282676764)) (node (node (lf 1286173) (lf 8781325800401094754324) (lf 1286173) (lf 1286173)) (lf 1712209) (lf 3424613) (lf 954857684774584364)) (node (node (lf 123708011454617) (lf 111063962566726) (lf 123708011454617) (lf 123708011454617)) (lf 123710025113761) (lf 1785867) (lf 112163071557696))) (node (node (node (lf 1138699) (lf 139650862334016) (lf 1138699) (lf 1138699)) (lf 864795044384964764) (lf 17114783975) (lf 131951596797976)) (node (node (lf 117108257235091) (lf 131957100593264) (lf 117108257235091) (lf 117108257235091)) (lf 1477224663142154308) (lf 3277089) (lf 17046929436)) (node (node (lf 103914654638229) (lf 130851816718356) (lf 103914654638229) (lf 103914654638229)) (lf 1080987069898670224) (lf 3449251) (lf 1144040760732860460)) (node (lf 163830185680906) (lf 1876069) (lf 139650862735424) (lf 1917000))) (node (node (node (lf 112711552868493) (lf 131956025983048) (lf 112711552868493) (lf 112711552868493)) (lf 12953575613) (lf 141304358887647) (lf 8265060162915189489688)) (node (node (lf 7822230220957683957892) (lf 114359142055956) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8634058124478159274122) (lf 3473717) (lf 1026940572277702684)) (node (node (lf 4228112407) (lf 122055857782806) (lf 4228112407) (lf 4228112407)) (lf 14295793812) (lf 10200743947) (lf 8855301945472603127860)) (node (lf 12617883818) (lf 2040037) (lf 1035951068658057312) (lf 131955623329876))) (node (node (node (lf 1302667) (lf 1053967670821290060) (lf 1302667) (lf 1302667)) (lf 15235375299) (lf 17248952545) (lf 9150611964845915668504)) (node (node (lf 2214797333) (lf 82472767504396) (lf 2214797333) (lf 2214797333)) (lf 5302214727) (lf 3391821) (lf 112161729380396)) (node (node (lf 35736342732825) (lf 108862389141536) (lf 35736342732825) (lf 35736342732825)) (lf 140202833862863) (lf 12080734260) (lf 1144039661758087220)) (node (lf 819754100241744018) (lf 140203907735787) (lf 702645109585575960) (lf 125359358771296)))) (node (node (node (node (lf 1335443) (lf 17047683192) (lf 1335443) (lf 1335443)) (lf 2039989) (lf 16175194321) (lf 9150395792063801491480)) (node (node (lf 12013723795) (lf 126458467762262) (lf 12013723795) (lf 12013723795)) (lf 47833655337027) (lf 3244301) (lf 1144013271868014620)) (node (node (lf 18143888187405) (lf 8781370836397368541204) (lf 18143888187405) (lf 18143888187405)) (lf 62128917192781) (lf 3457383) (lf 1053958872580653100)) (node (node (lf 8265006124671624773776) (lf 122059347443786) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 123709957996704) (lf 15301640203) (lf 123158187999296))) (node (node (node (lf 614411) (lf 1080983770222166080) (lf 614411) (lf 614411)) (lf 140200686117023) (lf 2039929) (lf 981890282084106264)) (node (node (lf 99516339658901) (lf 9150666047623862812768) (lf 99516339658901) (lf 99516339658901)) (lf 113813212455107) (lf 3162407) (lf 8855301932278463594524)) (node (node (lf 846764701413228692) (lf 8191048005539336503318) (lf 846764701413228692) (lf 846764701413228692)) (lf 14295916691) (lf 3187075) (lf 112162266251316)) (node (lf 129204227498147) (lf 1892455) (lf 116557292945492) (lf 116561923440716))) (node (node (node (lf 112711552966797) (lf 1117024657037197384) (lf 112711552966797) (lf 112711552966797)) (lf 12953559201) (lf 140203773386943) (lf 8265096191712208519192)) (node (node (lf 47832447000599) (lf 1310752) (lf 47832447000599) (lf 47832447000599)) (lf 1495237412451287052) (lf 3350935) (lf 1053967667600064540)) (node (node (lf 10805829783) (lf 7010528444612839030810) (lf 10805829783) (lf 10805829783)) (lf 122610245066955) (lf 1008889888475185176) (lf 8412670159695316156468)) (node (lf 12617883788) (lf 131407411962027) (lf 1080989263955099748) (lf 15033172054))) (node (node (node (lf 1695879) (lf 139653681872972) (lf 1695879) (lf 1695879)) (lf 55530505183301) (lf 3162371) (lf 9150666008041444212760)) (node (node (lf 10805780631) (lf 87970325725196) (lf 10805780631) (lf 10805780631)) (lf 7449731143) (lf 3424597) (lf 125355869110316)) (node (node (lf 10625612834976808796184) (lf 111062083518506) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1144037465621479630) (lf 119858847449099) (lf 125356540198966)) (node (lf 12148170901) (lf 140203907735759) (lf 1053928084912439320) (lf 136354475212896))))) (node (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (lf 170428463505430) (lf 140203773485263) (lf 94568200896536)) (node (node (lf 10805715085) (lf 1117009263874195540) (lf 10805715085) (lf 10805715085)) (lf 125908377182403) (lf 3326211) (lf 981879287236100124)) (node (node (lf 120407060603027) (lf 108861046964236) (lf 120407060603027) (lf 120407060603027)) (lf 16040730831) (lf 3318163) (lf 8855301941074556616748)) (node (node (lf 123705863954585) (lf 111063425695806) (lf 123705863954585) (lf 123705863954585)) (lf 1843297) (lf 12886007872) (lf 9150449851752004452406))) (node (node (node (lf 13221601413) (lf 1144026468423663680) (lf 13221601413) (lf 13221601413)) (lf 1116998272919437464) (lf 2023603) (lf 116558433779736)) (node (node (lf 1220629) (lf 17047568470) (lf 1220629) (lf 1220629)) (lf 1035941177349128326) (lf 3162391) (lf 116558702215196)) (node (node (lf 88521223397525) (lf 107762072190996) (lf 88521223397525) (lf 88521223397525)) (lf 123709085556881) (lf 3457393) (lf 1008926174841929772)) (node (lf 124256760709283) (lf 15369789635) (lf 16643981323) (lf 136352327729216))) (node (node (node (lf 1155085) (lf 1053968769527627840) (lf 1155085) (lf 1155085)) (lf 1144019871287656606) (lf 2040055) (lf 954846689523990552)) (node (node (lf 117108525670533) (lf 139653682085990) (lf 117108525670533) (lf 117108525670533)) (lf 129207314784459) (lf 3244331) (lf 8412670146501176623132)) (node (node (lf 2214846491) (lf 107762206408726) (lf 2214846491) (lf 2214846491)) (lf 22817710100) (lf 94567060045835) (lf 15704948788)) (node (lf 1053936882281627786) (lf 16040911047) (lf 136348502523990) (lf 131955086458956))) (node (node (node (lf 7527046286980775231620) (lf 8855392030659290234956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 13624713411) (lf 1148553160883421374) (lf 1144030863785885720)) (node (node (lf 711652314142883974) (lf 1704016) (lf 711652314142883974) (lf 711652314142883974)) (lf 114912724033677) (lf 3547567) (lf 98967589650476)) (node (node (lf 14966579355) (lf 104463939911706) (lf 14966579355) (lf 14966579355)) (lf 122060489179290) (lf 10470121500) (lf 1008926175378800692)) (node (lf 20401618988) (lf 130857655943338) (lf 1117019160485757030) (lf 2080854)))) (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 1107989974220161174) (lf 8855513644349823500462) (lf 8855211858086892765208)) (node (node (lf 1204243) (lf 1117012568583372884) (lf 1204243) (lf 1204243)) (lf 125908377182341) (lf 3178761) (lf 1144008873821437980)) (node (node (lf 981871590655615114) (lf 130851279847436) (lf 981871590655615114) (lf 981871590655615114)) (lf 14966972615) (lf 3490145) (lf 139649520042028)) (node (node (lf 123705863938193) (lf 114362363281476) (lf 123705863938193) (lf 123705863938193)) (lf 1585320401457250336) (lf 13690830859) (lf 1035947773277290550))) (node (node (node (lf 1630343) (lf 119859653034048) (lf 1630343) (lf 1630343)) (lf 12685058221) (lf 135255098540210) (lf 125354526933016)) (node (node (lf 46731190542357) (lf 128658163056740) (lf 46731190542357) (lf 46731190542357)) (lf 4899528773) (lf 3440925) (lf 15704752156)) (node (node (lf 103914386186389) (lf 8781559987581718446100) (lf 103914386186389) (lf 103914386186389)) (lf 1008921229322190992) (lf 3375481) (lf 139652607868972)) (node (lf 19596607540) (lf 15772442819) (lf 1008911876090232843) (lf 1785928))) (node (node (node (lf 1207006484530044938) (lf 1117004865827602504) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 1581121) (lf 141304358953199) (lf 1080947480969412632)) (node (node (lf 7822122132367603810436) (lf 81373255860236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8043708269824413548682) (lf 3260721) (lf 1144030864054321180)) (node (node (lf 2080595991) (lf 111060741341206) (lf 2080595991) (lf 2080595991)) (lf 14295908548) (lf 702645113813434392) (lf 981890283963154484)) (node (lf 3020251149) (lf 1974503) (lf 15705260171) (lf 123159530176596))) (node (node (node (lf 1302673) (lf 128657491853388) (lf 1302673) (lf 1302673)) (lf 14161600707) (lf 17249067201) (lf 8855446045267516456984)) (node (node (lf 1253401) (lf 7453151215494289850380) (lf 1253401) (lf 1253401)) (lf 114362968211596) (lf 3244363) (lf 981884785868062764)) (node (node (lf 8191210140627843104918) (lf 93469226123296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 123710025195727) (lf 1026915279751708683) (lf 8486511179185817124916)) (node (lf 12148170899) (lf 1648379043718676558) (lf 139654620708875) (lf 16107913328)))) (node (node (node (node (lf 1204363) (lf 2081002) (lf 1204363) (lf 1204363)) (lf 2039991) (lf 1974385) (lf 8412526029114077249560)) (node (node (lf 12013707411) (lf 1080992567657365588) (lf 12013707411) (lf 12013707411)) (lf 1026937276495052932) (lf 3293449) (lf 8412526031313100505116)) (node (node (lf 18143888236565) (lf 84672327663636) (lf 18143888236565) (lf 18143888236565)) (lf 62127843434569) (lf 3457381) (lf 981901278542725164)) (node (node (lf 7084274890716363292816) (lf 114362497499206) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141302345490593) (lf 1785995) (lf 116561118134336))) (node (node (node (lf 106507) (lf 1008926176184107072) (lf 106507) (lf 106507)) (lf 1564735) (lf 17114783927) (lf 136349643374616)) (node (node (lf 99516339626131) (lf 136355147104376) (lf 99516339626131) (lf 99516339626131)) (lf 1663051) (lf 3195173) (lf 981890282352541724)) (node (node (lf 103914654638221) (lf 6272586621870053474326) (lf 103914654638221) (lf 103914654638221)) (lf 1080987069898653840) (lf 3473785) (lf 1144046258291081260)) (node (lf 19998793738) (lf 23891583044) (lf 9060401224) (lf 16107044936))) (node (node (node (lf 95118293049477) (lf 1117015860944044104) (lf 95118293049477) (lf 95118293049477)) (lf 106115691421857) (lf 141304358887615) (lf 8412634115505134338072)) (node (node (lf 7822230220957885309060) (lf 1212436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1679437) (lf 3506485) (lf 1035947771532460060)) (node (node (lf 6375596055) (lf 130851950936086) (lf 6375596055) (lf 6375596055)) (lf 52232641372183) (lf 10201686040) (lf 139650056912948)) (node (lf 11611226252) (lf 2040049) (lf 1080987064931844192) (lf 136353669906516))) (node (node (node (lf 1695883) (lf 8855464088253328293964) (lf 1695883) (lf 1695883)) (lf 1613893) (lf 17248952513) (lf 1053968766843273240)) (node (node (lf 1261025489527685140) (lf 6272586616372495335436) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 6375989323) (lf 3457357) (lf 116559775957036)) (node (node (lf 53328528777241) (lf 114359947362336) (lf 53328528777241) (lf 53328528777241)) (lf 140202833862815) (lf 864790093561856052) (lf 1144040761269731380)) (node (lf 1482805) (lf 132507192090831) (lf 7822122132363240767512) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 954868679756546112) (lf 1597587) (lf 1597587)) (lf 1581209) (lf 17248952529) (lf 1144013271599579160)) (node (node (lf 14161207443) (lf 136354072559702) (lf 14161207443) (lf 14161207443)) (lf 47834058006599) (lf 3293453) (lf 981884784794320924)) (node (node (lf 1279039888305635348) (lf 7231889370199221420052) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 62128917192777) (lf 3162479) (lf 8855392013067104190508)) (node (node (lf 8265006124671624741008) (lf 122059750096976) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140752589668512) (lf 15435874315) (lf 125357211287616))) (node (node (node (lf 1155211) (lf 8412724209487914467392) (lf 1155211) (lf 1155211)) (lf 140200551833775) (lf 3080313) (lf 8412580072309605793816)) (node (node (lf 117108525703317) (lf 1080992568731107428) (lf 117108525703317) (lf 117108525703317)) (lf 120410416455883) (lf 3211559) (lf 139648446300188)) (node (node (lf 846764701413228684) (lf 87970996813846) (lf 846764701413228684) (lf 846764701413228684)) (lf 14698569923) (lf 3219847) (lf 116560312827956)) (node (lf 129204361715875) (lf 7449927751) (lf 1008922873824018516) (lf 14631403596))) (node (node (node (lf 6346382602072256233604) (lf 139654083772488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1153027620231151776) (lf 1153061708850118878) (lf 8412670144302153367576)) (node (node (lf 10256632915856673923090) (lf 1605700) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1495239061920055308) (lf 3408193) (lf 8855464061865049227292)) (node (node (lf 12819112095) (lf 7305676349792728727578) (lf 12819112095) (lf 12819112095)) (lf 122610245066907) (lf 1035911486239457304) (lf 1053958873117524020)) (node (lf 12819226795) (lf 131407411765419) (lf 1080989262411497483) (lf 15301640278))) (node (node (node (lf 1433759) (lf 9150666036628746534988) (lf 1433759) (lf 1433759)) (lf 55531042054213) (lf 3187075) (lf 1144046256948903960)) (node (node (lf 10805780629) (lf 7453250294686092181516) (lf 10805780629) (lf 10805780629)) (lf 7449862223) (lf 3473749) (lf 15704883244)) (node (node (lf 10625756950164884652056) (lf 107764890763326) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1008928926708908190) (lf 1035926879402246196) (lf 15704965174)) (node (lf 12685058197) (lf 140203907735727) (lf 8855139800492854706200) (lf 17047486560))))) (node (node (node (node (node (lf 1138821) (lf 17047519332) (lf 1138821) (lf 1138821)) (lf 12819292339) (lf 140203773485231) (lf 7822194189957278826520)) (node (node (lf 14026940557) (lf 1026940576035799124) (lf 14026940557) (lf 14026940557)) (lf 125908377247941) (lf 3482023) (lf 8264916049926136627228)) (node (node (lf 120407194820755) (lf 111060070252556) (lf 120407194820755) (lf 120407194820755)) (lf 13893198023) (lf 3342687) (lf 9150449846254446313516)) (node (node (lf 88521223381137) (lf 114361960628286) (lf 88521223381137) (lf 88521223381137)) (lf 53332689952801) (lf 12885426187) (lf 1116992771199664182))) (node (node (node (lf 13221666949) (lf 981901279884902464) (lf 13221666949) (lf 13221666949)) (lf 12953559221) (lf 1859795) (lf 10201251864)) (node (node (lf 29139004465171) (lf 1117024657037197398) (lf 29139004465171) (lf 29139004465171)) (lf 126457193447558) (lf 3326231) (lf 14631010332)) (node (node (lf 88521223397517) (lf 8781532965983954173972) (lf 88521223397517) (lf 88521223397517)) (lf 132505178579089) (lf 3482023) (lf 1026940573351444524)) (node (lf 6778429485) (lf 15369789603) (lf 16644137080) (lf 17047224384))) (node (node (node (lf 42334217805837) (lf 1144040762075037760) (lf 42334217805837) (lf 42334217805837)) (lf 1144019871287591070) (lf 2105593) (lf 1008889885857742872)) (node (node (lf 117110136348821) (lf 1144046262183395430) (lf 117110136348821) (lf 117110136348821)) (lf 129206509461699) (lf 3309867) (lf 1053958871506911260)) (node (node (lf 2214846487) (lf 7453376400973216923670) (lf 2214846487) (lf 2214846487)) (lf 186922681532436) (lf 9060401163) (lf 131953475846196)) (node (lf 1053937981793255562) (lf 16577781959) (lf 17046757462) (lf 136353133035596))) (node (node (node (lf 148439304486922) (lf 9150539935839179931724) (lf 148439304486922) (lf 148439304486922)) (lf 14161584323) (lf 17249067257) (lf 139648177979416)) (node (node (lf 819738705199775878) (lf 5534689831825006821388) (lf 819738705199775878) (lf 819738705199775878)) (lf 114362968260804) (lf 3408201) (lf 7822230229749414133804)) (node (node (lf 12819095703) (lf 8191210137324945391642) (lf 12819095703) (lf 12819095703)) (lf 120410617757850) (lf 11543085067) (lf 1026940573888315444)) (node (lf 20402012204) (lf 129207784521898) (lf 131957099724811) (lf 15034171488)))) (node (node (node (node (lf 1204359) (lf 17047535718) (lf 1204359) (lf 1204359)) (lf 1499317) (lf 9372026984762365821102) (lf 9150359763266782461976)) (node (node (lf 1543675923) (lf 8855464092651374805076) (lf 1543675923) (lf 1543675923)) (lf 1026937276964839618) (lf 3211529) (lf 98966515908636)) (node (node (lf 981870491076804746) (lf 7453160227091591118868) (lf 981870491076804746) (lf 981870491076804746)) (lf 16040714439) (lf 3514795) (lf 981896880496148524)) (node (node (lf 123708011454621) (lf 122058944790596) (lf 123708011454621) (lf 123708011454621)) (lf 193520556703776) (lf 14227767307) (lf 9150666024534118629430))) (node (node (node (lf 2162712) (lf 128655746056256) (lf 2162712) (lf 2162712)) (lf 12685058205) (lf 17114800375) (lf 126454038577176)) (node (node (lf 46732801155093) (lf 1117018066544164964) (lf 46732801155093) (lf 46732801155093)) (lf 5436416071) (lf 3178785) (lf 131951865233436)) (node (node (lf 103914386186381) (lf 114359142055956) (lf 103914386186381) (lf 103914386186381)) (lf 1080978823360118928) (lf 3408249) (lf 8855446056262632734764)) (node (lf 2408502) (lf 15772442787) (lf 1026926277217255488) (lf 15033172040))) (node (node (node (lf 95118293082253) (lf 1080980466318344264) (lf 95118293082253) (lf 95118293082253)) (lf 4362592289) (lf 141304358953183) (lf 1116976278525247512)) (node (node (lf 7822230220957885309074) (lf 87970862596116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8634004080183119200394) (lf 3391797) (lf 119857237114908)) (node (node (lf 4228112411) (lf 8191264178321450680342) (lf 4228112411) (lf 4228112411)) (lf 14295908500) (lf 819738704125280280) (lf 8412580087702768582708)) (node (lf 368653) (lf 2040039) (lf 136354072559627) (lf 125358553464916))) (node (node (node (lf 1433745) (lf 1080983771027472460) (lf 1433745) (lf 1433745)) (lf 15235342531) (lf 17249018081) (lf 1053967667331629080)) (node (node (lf 1677910037) (lf 81373255860236) (lf 1677910037) (lf 1677910037)) (lf 6376005711) (lf 3293515) (lf 9150404810258172526636)) (node (node (lf 1318945) (lf 104464342564896) (lf 1318945) (lf 1318945)) (lf 140202833862875) (lf 1026915282369413164) (lf 1144037462734798900)) (node (lf 12282388643) (lf 1648379043718676558) (lf 6346382606463792283672) (lf 16644784248)))) (node (node (node (node (lf 1335435) (lf 136355548954736) (lf 1335435) (lf 1335435)) (lf 1581237) (lf 7584211025) (lf 8486313005409049673752)) (node (node (lf 14161191059) (lf 1144046260975435860) (lf 14161191059) (lf 14161191059)) (lf 8412670172895966150788) (lf 3178765) (lf 1053941279320604700)) (node (node (lf 18143888236557) (lf 7453205263087864905748) (lf 18143888236557) (lf 18143888236557)) (lf 53331750395977) (lf 3506533) (lf 8265096202707324796972)) (node (node (lf 8264866511433774596240) (lf 122059079008326) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141302345375905) (lf 15033491552) (lf 12885606464))) (node (node (node (lf 221195) (lf 1026940574693621824) (lf 221195) (lf 221195)) (lf 140200686117047) (lf 16577781943) (lf 17046896664)) (node (node (lf 117108525670547) (lf 17047568602) (lf 117108525670547) (lf 117108525670547)) (lf 12175202411205714526218) (lf 3227941) (lf 8412580074508629049372)) (node (node (lf 103914386137229) (lf 7010456384819777716246) (lf 103914386137229) (lf 103914386137229)) (lf 14698586323) (lf 3506553) (lf 105565196386356)) (node (lf 96218878664867) (lf 15369789637) (lf 123154362794056) (lf 16643981384))) (node (node (node (lf 112710479093893) (lf 131957099724872) (lf 112710479093893) (lf 112710479093893)) (lf 12953575585) (lf 140204310388959) (lf 8855355973274968883224)) (node (node (lf 47830433718291) (lf 1228822) (lf 47830433718291) (lf 47830433718291)) (lf 1495239061920104516) (lf 3522869) (lf 8412724189696705167388)) (node (node (lf 6375858207) (lf 6272613645666841002010) (lf 6375858207) (lf 6375858207)) (lf 188022797295686) (lf 83571943997464) (lf 1144026467618357300)) (node (lf 103365704237196) (lf 136355549855972) (lf 1080987063388209163) (lf 17047388244))) (node (node (node (lf 1302663) (lf 9150611993433217990732) (lf 1302663) (lf 1302663)) (lf 55530236715075) (lf 17248821441) (lf 1080992563630833688)) (node (node (lf 88520954929301) (lf 7453178237092054122508) (lf 88520954929301) (lf 88520954929301)) (lf 7449731147) (lf 3490125) (lf 14631141420)) (node (node (lf 53330676293661) (lf 122056528871456) (lf 53330676293661) (lf 53330676293661)) (lf 140202699612367) (lf 918833285130780683) (lf 1144046258827952180)) (node (lf 20669964308) (lf 132507192090799) (lf 981870490874511384) (lf 15705309280)))) (node (node (node (node (lf 1597603) (lf 128655745941568) (lf 1597603) (lf 1597603)) (lf 2040001) (lf 140753663541456) (lf 105563317338136)) (node (node (lf 12013756563) (lf 1117018059967332438) (lf 12013756563) (lf 12013756563)) (lf 56630151028807) (lf 3162383) (lf 105563585773596)) (node (node (lf 1279039888305635340) (lf 93468420816916) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 123709085573325) (lf 3285391) (lf 1144030865128063020)) (node (node (lf 8265006124671490523280) (lf 130855843250256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1153045214564843680) (lf 1916939) (lf 126456722931776))) (node (node (node (lf 1269899) (lf 1053965470992695360) (lf 1269899) (lf 1269899)) (lf 140200551833759) (lf 3080313) (lf 1053947876122034200)) (node (node (lf 117108257235077) (lf 1117021365750136932) (lf 117108257235077) (lf 117108257235077)) (lf 129206509478091) (lf 3227943) (lf 7822338307344378200092)) (node (node (lf 846763051944411276) (lf 93468555034646) (lf 846763051944411276) (lf 846763051944411276)) (lf 14698569875) (lf 3416479) (lf 14631206964)) (node (lf 783720904639398026) (lf 196819964190790) (lf 1035944471588290644) (lf 123158993305676))) (node (node (node (lf 7526974222789667537028) (lf 954875276960628812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 5033730115) (lf 1153061708850118846) (lf 1053958871238475800)) (node (node (lf 10256777031044749778962) (lf 114362497499206) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 114912724082885) (lf 3440961) (lf 1144040759659118620)) (node (node (lf 14966595743) (lf 7674611231267590848538) (lf 14966595743) (lf 14966595743)) (lf 122610245001371) (lf 1080947482513244184) (lf 9150539922645040398388)) (node (lf 16040452267) (lf 129207851638955) (lf 1080989264223535204) (lf 1917014))) (node (node (node (lf 1695903) (lf 1144046260438564940) (lf 1695903) (lf 1695903)) (lf 55531042086981) (lf 3227907) (lf 6641602571436743295004)) (node (node (lf 87971199107220) (lf 93467883945996) (lf 87971199107220) (lf 87971199107220)) (lf 14027448523) (lf 3490133) (lf 136350985551916)) (node (node (lf 10625756967207516225564) (lf 7674737351848366751806) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1144037465621479582) (lf 1080962875676033076) (lf 131953610063926)) (node (lf 103366241173652) (lf 140203773485287) (lf 9150287705672744402968) (lf 126459138850916))))) (node (node (node (node (node (lf 1204357) (lf 15705358438) (lf 1204357) (lf 1204357)) (lf 12819292311) (lf 9372026984762366017742) (lf 8264916047727113371672)) (node (node (lf 14027071633) (lf 1035947775290556500) (lf 14027071633) (lf 14027071633)) (lf 117111747289221) (lf 3514795) (lf 1053936881274028060)) (node (node (lf 711654513434574986) (lf 114358605185036) (lf 711654513434574986) (lf 711654513434574986)) (lf 14966972619) (lf 3408225) (lf 954857684640268332)) (node (node (lf 123705863938201) (lf 130854635290686) (lf 123705863938201) (lf 123705863938201)) (lf 193520556818512) (lf 1105992) (lf 1008926175513018422))) (node (node (node (lf 107762072780933) (lf 8265096213702441074752) (lf 107762072780933) (lf 107762072780933)) (lf 12953559213) (lf 1859763) (lf 14630977560)) (node (node (lf 46732801122323) (lf 1035951074228093024) (lf 46732801122323) (lf 46732801122323)) (lf 126457663250566) (lf 3490073) (lf 123155772080156)) (node (node (lf 103914654638235) (lf 108861583835156) (lf 103914654638235) (lf 103914654638235)) (lf 132506252353681) (lf 3506545) (lf 1035947772606201900)) (node (lf 19596214316) (lf 15772475619) (lf 2080779) (lf 13690830920))) (node (node (node (lf 1206988891270258698) (lf 1144046259633258560) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 9371810785588483047582) (lf 2105533) (lf 1026904284635660312)) (node (node (lf 117110136283269) (lf 139654084771952) (lf 117110136283269) (lf 117110136283269)) (lf 129207314800843) (lf 3178801) (lf 8855392004271011168284)) (node (node (lf 4228128799) (lf 108861718052886) (lf 4228128799) (lf 4228128799)) (lf 186922681532436) (lf 123154362793995) (lf 136351522422836)) (node (lf 1417261) (lf 1108016365720846534) (lf 125358956118027) (lf 17047322700))) (node (node (node (lf 1187979) (lf 1117004865827684428) (lf 1187979) (lf 1187979)) (lf 15235326147) (lf 17249067249) (lf 8412724187497681911832)) (node (node (lf 819742003801809030) (lf 5903624713299868942348) (lf 819742003801809030) (lf 819742003801809030)) (lf 114362968260748) (lf 3457353) (lf 981883686356418604)) (node (node (lf 14966579351) (lf 108861986488346) (lf 14966579351) (lf 14966579351)) (lf 1826911) (lf 94567060389932) (lf 139652607934516)) (node (lf 20402012224) (lf 1071985919098699946) (lf 136355146457208) (lf 15302606948)))) (node (node (node (node (lf 1335431) (lf 16108044400) (lf 1335431) (lf 1335431)) (lf 1581239) (lf 9372026984762097385646) (lf 98966247473176)) (node (node (lf 10134659219) (lf 9150611997831264501844) (lf 10134659219) (lf 10134659219)) (lf 954875284410613892) (lf 3227913) (lf 810733699665920028)) (node (node (lf 981871590588432522) (lf 82473304375316) (lf 981871590588432522) (lf 981871590588432522)) (lf 16040845519) (lf 3391845) (lf 1144026467081486380)) (node (node (lf 123705863905425) (lf 130855037943876) (lf 123705863905425) (lf 123705863905425)) (lf 141302345490641) (lf 14228217940) (lf 12885491776))) (node (node (node (lf 2162760) (lf 1116998268757917760) (lf 2162760) (lf 2162760)) (lf 12684992669) (lf 16712130791) (lf 15704719384)) (node (node (lf 46732801187861) (lf 139653279334500) (lf 46732801187861) (lf 46732801187861)) (lf 5436416069) (lf 3244321) (lf 136349911810076)) (node (node (lf 88521223348365) (lf 122055723565076) (lf 88521223348365) (lf 88521223348365)) (lf 8855446076609906966672) (lf 3424633) (lf 9150593961442522431532)) (node (lf 2408550) (lf 8634112179769926238370) (lf 1026926277485690944) (lf 15301640264))) (node (node (node (lf 112710479126669) (lf 136347495612488) (lf 112710479126669) (lf 112710479126669)) (lf 175926223028256) (lf 141304358953151) (lf 7822338305145354944536)) (node (node (lf 7822230218758660702340) (lf 108861583835156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8634058124478226456714) (lf 3424565) (lf 139648446414876)) (node (node (lf 6375596059) (lf 114359276273686) (lf 6375596059) (lf 6375596059)) (lf 117112082825364) (lf 10201653272) (lf 8486367063997741006900)) (node (lf 103915460059277) (lf 1974501) (lf 1026943869403299936) (lf 15705210964))) (node (node (node (lf 1695889) (lf 9150593979034708475980) (lf 1695889) (lf 1695889)) (lf 14161633475) (lf 17249018049) (lf 8855464059666025971736)) (node (node (lf 2214797335) (lf 6272568601973985820684) (lf 2214797335) (lf 2214797335)) (lf 7449747535) (lf 3342667) (lf 11543314476)) (node (node (lf 35736342749209) (lf 107762877497376) (lf 35736342749209) (lf 35736342749209)) (lf 123710025195679) (lf 12080021515) (lf 8855464075059188760628)) (node (lf 12282388627) (lf 132507192090855) (lf 85772107743256) (lf 2080986)))) (node (node (node (node (lf 1597579) (lf 17047617648) (lf 1597579) (lf 1597579)) (lf 1482905) (lf 202317723713616) (lf 1053941279052169240)) (node (node (lf 10403111059) (lf 125358956118102) (lf 10403111059) (lf 10403111059)) (lf 1026937276964839556) (lf 3195149) (lf 9150395794262824747036)) (node (node (lf 15944730714125) (lf 87970862596116) (lf 15944730714125) (lf 15944730714125)) (lf 62127843418185) (lf 3539301) (lf 8486457131592242069548)) (node (node (lf 8265006124671624773784) (lf 130855172161606) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140752589668560) (lf 15033524320) (lf 14631305280))) (node (node (node (lf 352267) (lf 1035947773948379200) (lf 352267) (lf 352267)) (lf 140200686117039) (lf 1144050661371723958) (lf 7822284261949826400280)) (node (node (lf 117110136283283) (lf 8855464099248444571744) (lf 117110136283283) (lf 117110136283283)) (lf 1486229663507824650) (lf 3309861) (lf 1053947876390469660)) (node (node (lf 720662262378037388) (lf 84672461881366) (lf 720662262378037388) (lf 720662262378037388)) (lf 14295916739) (lf 3539321) (lf 12080185396)) (node (lf 129204361732267) (lf 15369781444) (lf 1026932871938015243) (lf 2080840))) (node (node (node (lf 112711552835717) (lf 17047568456) (lf 112711552835717) (lf 112711552835717)) (lf 17248559295) (lf 140204310257855) (lf 9150503878454858579992)) (node (node (lf 30238650343447) (lf 114359947362336) (lf 30238650343447) (lf 30238650343447)) (lf 1495239061920104460) (lf 3522871) (lf 1053965468576776220)) (node (node (lf 10805829787) (lf 87971265249306) (lf 10805829787) (lf 10805829787)) (lf 188022327394326) (lf 83571944112152) (lf 981901279079596084)) (node (lf 103365704237196) (lf 131407411962059) (lf 1117015861950873696) (lf 1785942))) (node (node (node (lf 1433735) (lf 9150621000632472748108) (lf 1433735) (lf 1433735)) (lf 46734412161093) (lf 9482770504547611443392) (lf 139653681446936)) (node (node (lf 10268893333) (lf 84671790792716) (lf 10268893333) (lf 10268893333)) (lf 6375989319) (lf 3391829) (lf 123156845821996)) (node (node (lf 53330676293657) (lf 130852622024736) (lf 53330676293657) (lf 53330676293657)) (lf 140202699612319) (lf 98965106901044) (lf 123157516910646)) (node (lf 12685058227) (lf 140203907735783) (lf 8412417942723020161048) (lf 131956428636256)))) (node (node (node (node (lf 7158066364012550996100) (lf 139650862219328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16711688345) (lf 2023651) (lf 10201137176)) (node (node (lf 14161240211) (lf 131957099724886) (lf 14161240211) (lf 14161240211)) (lf 56630687899719) (lf 3244303) (lf 10469572636)) (node (node (lf 1279038238836817932) (lf 104463537258516) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 132505178595533) (lf 3309935) (lf 119858310856748)) (node (lf 12013887651) (lf 140752589553824) (lf 1917067) (lf 15705047104))) (node (node (node (lf 1400971) (lf 1053967670015983680) (lf 1400971) (lf 1400971)) (lf 864796144030826654) (lf 3080313) (lf 9150449835259330035736)) (node (node (lf 117110136316053) (lf 9150666049822886068324) (lf 117110136316053) (lf 117110136316053)) (lf 120410282221763) (lf 3309863) (lf 1144026466007744540)) (node (node (lf 846764701413179532) (lf 104463671476246) (lf 846764701413179532) (lf 846764701413179532)) (lf 981901281160872082) (lf 3383707) (lf 123157382692916)) (node (lf 8633859947400709554314) (lf 16040911075) (lf 1080980466318344203) (lf 125358016593996))) (node (node (node (lf 7527046280383705464964) (lf 981901280690208844) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 5033746499) (lf 1153061708849987774) (lf 8855392002071987912728)) (node (node (lf 87421443301523) (lf 1622086) (lf 87421443301523) (lf 87421443301523)) (lf 114912724082829) (lf 3506497) (lf 139653681479708)) (node (node (lf 10671579287) (lf 8191120065332397817882) (lf 10671579287) (lf 10671579287)) (lf 122060489244874) (lf 1116976279532273688) (lf 1144030865664933940)) (node (lf 16040583343) (lf 130857656139978) (lf 139653278367755) (lf 16107044950))) (node (node (node (lf 1695919) (lf 119860995211348) (lf 1695919) (lf 1695919)) (lf 117111747289283) (lf 3293443) (lf 94568469331996)) (node (node (lf 1269787) (lf 104463000387596) (lf 1269787) (lf 1269787)) (lf 14027448519) (lf 3539285) (lf 17047060524)) (node (node (lf 10625756967207516225560) (lf 108864402407486) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 1144037465621381278) (lf 100064618414134) (lf 981890284097372214)) (node (lf 1499191) (lf 131407411994831) (lf 1144000077459849240) (lf 15705342052))))))
set_option maxRecDepth 524288 in
private def p18688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0664a7f84e60d02197c33506950a5e042832e84d309a4154428d851a002c14b4a7d810a017a53dc02305c2098c1474a79866a0d3253bc27305b129d628783b294e709f416c4a7189ee0d02537c335069d29b620c83de94d711d41cb4a6988e21122112c2250891299e14283b694cb297c1a14a6387420f7a530c2c306bd297e27e853508752976296843a94b711cc2244a5984e60eca52bc0c3069d29561d283a3003d294e1a18341014609cc09f82eb02da2946188838c949f0cd41af4a4d88420d7a525c3fb07f202045228327073929261fd8080948f10ec26e824e948b062c0c08080948703140fe496581760d3208fc0af023d0b5e01c803306320b5a4a0c035006624e60ba811c926b0c04193808085eb00e417a849c859f00ec041808082ab008c02e4151859e0b4413182ea829b05340a58940829b053449a815312c905360a8814d02aa24e250ec087143925060a7814d128127ce0ae808713e529061d383de947f00f41b8836d010200340844a3d82be025c0834a3b813a041a51cc1510402036a51bc09102ae048c0834a35820e042c04f835e9467056c0cd4a05875a2812518c30106fd28be219845a945b056c0c9426d84da09ac2154a2b8a3a0a3a514c2ff0551289e1fc845a944b0e440cd40f781ee0322511c40308b528861f883e2943f01fc1954a1d87220662261c169047d06c60d884c30351286e207840d14330e9c1f24a1787e6020250ac08f01d1271e18789c686170c2c1544a1386160a9a508c3a107c9283e1308a0d86160a824e3c459138d282e17f89e8898b072c262441b8836112212bc257089127a613082a093cb007414849c783be103a29dc53b047d147e0e5851e8a7b0c34151453b83be116a29cc13300b514c622c81df048d14a60ef823e8a4b123c016451f8362271c01644c5808e13140d841b3806e07240d9451d84ce099421544c3896a130a28cc1cd0a31146e043832a8a3300cc4f4449580661252289c14513c9012e019804a808f00cc02342b580720ad215bc039056d012601980488a230c6416a450d8a621442278c53d09e112a629e84a888fb14a423e44b58a5212d224ec539093911e629c847889c714e428d44e189c6138226ac4e309a9142e286850a89fb143427e44f58a1a13d2274c50d09d11416292851889e7149427944e78a4a139a281c5250a25136626c8504896f140c28f44b38a0612da258c51d0961120e29d84b28003120c000447d88fa000223cc479000106fe01f81be939f00fc4e749b5810e26d2165c0410595018e01d806280bf00ec02f42cd80820b320e2c03f038906f601f81bc838300fc0e041c3807e070a070c02901c103a601480e880bb00ec02e405b8076016a030c03b00c1038e01480e2821300f40844107807a041a086c03d02190a9601582a4854f00ac15349bd84d226f2504c4690891281e07b8a0282f305e40164a058756007a501c08f01cb00a40724a01844e0742260c15901cf00a407341e3849a078a0d9c4c1036527fe23a89c0936f0e444db42a980560aa24fec15d070127ee0e681a693f305741bf49f787e227d623384609353021c19644ef89b213ba25fc30305cd11fe000847f097d079e01f89a880cb019420a81e693e70c040404495892a012a167c041059d0b4602082d093e3080436249c7891e130a263c495008d127624e806483cf131c0f34481890206ba24dc49b097d1d6e07786c58d8a140c25f81ac8d8b124c016469580fe0cc2257c02902ce038a24ac49500c905e625781788a5f123c24c41b1806e06c2262c4c50937140c24d44dd8a5e137230bc65d0c2e1d6c05586948cbb197405480ad0d89197632e80af0bf111fe281847e890f121c27e433386660e22297c5310a5d13de29e84f6898313044e381e293df0c8420e49ed8606020225ec529097912be257848f8a52123a4f5c07d0491276e4ed843c892f14ec24b45238a46079224ac49d0a72125225cc1cd03c911ee25c847b091600ba24fc49f00c905960b28029040e039a4f4c04703c6279e24b853b0991128e29c84a293cb03bc26bc02d00ca135c24549e38a7212e2256c17900ca135c256410b807a042a4f0c4a30a72122a4ddc03f13c1128602089ba890312fc0328481094127860ed81c093bf078c291c065098f131c26bc53909391216036824884871214291410f807a043a120c24300f60902244c48909ad121e243853493bb05cc1c449db8a5a133629e84cc8a130a7c1aa44f98a1213e41a144df8a16121c26f824e93b305dc127420381b2080a4ebc325083913e629884f893ab10b422e44a7890e129a29fc18d073d140629f850093a712ac267c531099d274600c801b075d06fe0d081dd037d273e0ed81bc939b0b0c17249cb88760e1c199c52f0a621422194c32900de0cca4e4c00700360a3a480c1cd1201271e29c84c6938b01ac037837a938711ac4e0c22708910a8601582a0937f01cc03c801e937b00ac18282a093770c1c16849b9812a0cfa4dbc301033b05741bd4197833a01ac0cb49b587220c0419849b3885a10c41ea49b1872a11224d7c47508910df60208263135d0a8e015826105450de61be807d06f126be16e82fd059526b61178448935708a422449a983ba07024d3c52d0a1f14f428749a5866e0ce400f49a3862a267a4d0c317063621ba4cfc29f0561) (ReplayFast.packedGroup 6 0xa40158947072225c40a280ef00f201dc03a80690022122c24884b102f605fc088824b0eb609340ff897f048e14c41b68a3f132e259c17a81151322240c16f82ca8ab32a6c196454983f600340018558872b0e4c2c1839a872711c403c80690052152415682ab071e26344cd8951072a0cb44ba82d305c6051414e8908871f11a423a807700ea00a41c9838f12e6253c3ad81ff0402091c4c245498b7611a401585b10ba6152428945bb805600a44a345b188d211d42dd85d70b9e16c22ebc02b0ba726541c989708b9f11a423a807700ea00ac014824d0b9e091c0ff875b128d173e4be838f130116ee2348471062617a22d9c39f0b0711242bfc0fb001a000c0fd8131019112560348079065a00440018a9a853b073414e413580d2000c09a429d892a012c14e855f893212f40d745598452086c064451f83c2160a1fbc55907d615042eb807900ea00ac156855f0afe174421d852d0a66143c121851f0b660dfc21883c707d20fdc20b85d28b670f2c56e457f853e17022afc2ab055a01e4034898b0936157c198455987d601e4034802b0ab215fc2dd8989055e09ec4c988d10b9d15fe2ac807900ea00ac4ca85b3069515661f585470a4601d40158029119e26544a388e512e215fc3ad85130ab227c40ff82ef043625fc298899691cb01d4034802b01f606540cd8111025e092c28c890291a30f3c19848cf87d615042eb82730bc70ac42738533087516d62da852c8a4700ac29189268b870b8c547841b0659148e155852303ca15322afc3bb079617422a6c2ad1259148e15582ad125e234403c8075005600a41c88923121e245c07e80ef15aa148c53c834d070210842128429078e116448f820b0a99148e008800307920a4a1a2ca5f0689147e13983b50766173a1f5c38307d5132614e81ae87d72b844e583ea892f06bc0ff855a87d70fac570854100f201a424b8add066213242af802d0d8a086c108848b0ab6278c0d744c98052253c03a806901d603bc4b9819503360444097824b0a32241a24bc4970a820f2c2f1829f0b85126e4c58017131d125e1f58ae10a8201e4034802b13260cc44e5849712e203ec56c841a892f00ac014894700ee01d4077875b0abe27c40ff821b047e25fa1f5c3eb0056233a1f5cae1055624b40f2c07900d20cac198801707d624941dd82f905a6104c0f28ae312410796169841300ee003c16f841b11d200cc0f281bd1236072c0d7849b00950fae169841305ba0b8c20d892900ee003c01c82f103ca06f41f58ad901d623b428f891c83cb01d403481c7045e089c0cc80290a46079426484970096239c0a288e487d700a41f58911123224ac077814511d700e417884d687d700a417c83eb122a243447580ef028a00cc26b43eb85e2097c1dd83ea95c7097c1f54135826a016a1aac4410a5614041aa44878882121c1a04ae1855a2b7e01588de95370f3c148499d85860f7a2d9c33506f50cce1998440856b097c15a45a980ea0034087455d8022000c1e782928aab2a6c27d4541844215042aa821d00ea01a40cd83d30aba15fe0158029055a251c07789708abb156418d855c8aab088403a80690052155410e8213033616a42bf893b01b216ca2a0c2210a81156e03a802b0052253c4c9820107762614298899c8a83087403c807500d200ac014819b079a0f4c198894f132625cc07785a90a82156c14e851295bb01e4034833113352b6e0068003019608b40674ad980ea01a40cd822903292a061178a808b6b13340fa45a98b6a15540bb85a895af08b4224454d8402153256ac55b0aaa0a7c2ab401780f201a400b447b88f606ba569c4250852068a186c30d05512b461d383e6944f119c5134acf85c213b613182ca896f10cc22e435b86b6043a1f5c2b507d612dc2764acd84e210aa565c06900ce098c012801e81eb03d407140e9813603a2564c12b01a504ee117813b027e02440874ac786120f5c13882cc958b29141ce47598eb22b142fb80ad0d852b1605480af0cb51d66309869301561d620c8c029032203f2561ca750a592b06218845a954310cc11a8aa0957f09e41d94abd866a0e441b08a3714f12aee0ad8a86957309ec53a4ab785860ba227ac3b305aa13d428a4ab583d602dc0fe41d5845e01640ea4a198046018a290c041007e2862286c50d0a412ace18b841693b7010401e8362802f10641984005808200fc508803b002e00144ed4ab184fa0eca557c27d06812ab61bd8460954f02b42b849db85260ba22d2c0af0ae3276c0fa45638a6e10ea269c21d09a616922a9c229007600f455344d3843608542a98571155a158c05481f509a613f41a1858f1546164a556c571007600f4114843f0a5a13340fa80a302792aae020803b06420b9a554c041007a0db41b14aa7831a04ea551c041007a2a8a27fc1f509aa13fa552c03b007a04ea551c33506c92a86235845e877f0efc2154a9f8486105a54ec03b007e075254dc50307652a66020803f1441258e4b1896d022a23fa54bc48706852a561f8841c822f045c47c4a938046017a548c19f034210aa547ca7d045e0172546c161020d2a2e0ad8080934f0c3415344ef934e10f2000c4ef00012a261578942950f00fc0ed8080950b11a422d430582be025c0744269860a09a2541c16103b608fa540c059027d11be237844881a7024408340cd81a6)) (q (ReplayFast.packedGroup 6 0x151617e83090839150e18a83948a830bf4166453984fa003a298c17502e2199a292c22703b1148e16882fd05d511e623c86b48a3f05d42fc4519850e295a289c091019113f651b839a89eb05d418d838c89c7119420344dd80b208bc26344d9814607d2264c471072d131e220852d0a6a13dc2858a52898b11a456044b5864211c420e44a588d6116a251c4fd0a29127618481dd038a0074168449b84e60eda24cc0870661125e0ba8120892b02bc05685fe89230ad4090448f89ba10f2246c27b0681122e15083c688fb0a241db447b82ae020223cc1730c7510360ba811a881301b403581c50032041a203c42d08bd0fde057834789fe0d1a1f6c0a90c450fae4e1881287b30774206439584f213d207ac15901e90e3e0428a8e8717057450e423588d608d204fc163013d0d6e1158a9c837f0f640df435388ca275217cc3bb08f50bb618781dd01010ad64e981f4853b0c641c34299831a0e7212ac0ad068508d611a84b6834f020c29c4191810a01820bfc30903ba0f6c205411788d2117a024c049022e255a04fc09f06b5053e19a836081af058c069408d885614741d4801e80f311cc20e407587860c32034c245145e08fa015c3ab05820f7a014c40700fe102200bc19513fe064a007cac30879000e03c806900522b7c00182ab055a250c4a782ed11e2003c195801705a6254c1dd855f0269003e014800315be003c156894f00ea25441c8893b01e200aa03ac0290556250c156894f05da23c4051836700ea03f449d839b023203c4223817e80eb00a4156894f0556250c1b382f505da23c405181a700ea01a44d881cd011a064c088822f024e011c2b38363079a0a7c2e4408d80520aac4a182ad129e028c0d3894b04be0bc401c80eb005a122c24e808d029e29e42d48936814f126425a81a8811b278c0d783b9053e035c2a28479042e029c046411385e20ad206ec46708b5035e2dc829f0b7902362bb829f0af5004619f842a8007003c0468adf01460ab407680030022035c0c8802d0916128c4f186c503fe06bc06e855b1335035e0018adf055a004400780ed01ae266c089839f01da0234016848b0946278c51c89850d8a095424b411395be0ab41c74011801e0044051802901fa0a72024c119022623da015c0a3005203f42a740118022000c1c8800f01da2b7c15583eb1319004600780a300060e441c18adf01da02340d382ed00562b7c48489990066097c01684790915000e00185410b41000e2ca807900d2000c1988413001e03b456f82ad0556004424d802d05f20eec24584e307d9004656f84410a6a142c03c806900060cac1698331001e0ab4051807505da157453c837b072a0a641a9890900920e2a001cadf055a0aac4c5800f014601e403a801100060e5414f8353133610ec1bd853514f2142c1498387079217421cac00f01da2b7c15680a3005217042ab844101fa14d40b6850b07190e4e212834c8057054c17b8353005603721b4c4210852082a024c033011a012423e849885db01e403480030b8503760a9835301b90abe246802c834f004400182dd06fa29e41474047839a1464023824b093212d425e81a7035a07cc0ff8222808f0734023429d81da153a123c27b131107964c482af1325072e099844882ff04fc2a5417b81e21492024c11900910516212834e828708043ad4135839a012a06bc3530aad00ae25284d906d1003e06b800f02f601dc01583670052264c4a382ed02a604d44728971070a151c289413580ea01a40158397073211d407d8193022204bc4818033039a131a03bc2ad11c5003e06b836700f201a4014800f00ee0aac09a890f12860e4c20d89b1065a24ec169829c826b035c03b8353001e0d9c03a8069026a0fac07580ef05ea245c0c989b1045e04cc2b381cd11d904d61a9836707260e5203bc02b0052251c06b800f06ce00ac03b80ef124e25c41c989b080ef035c00783670d8a27c40ff802b124e25fc1c9844900ee01d423a8469048d003e03c807700ea01a401580290662003c4938947083615fc4b880ef0eb627c40ff814312fd003e03c806906560cc403b8029001e0aac20d81e50afe0fdc0758145026a06f40e5817f1275072e1a980ef0ace23e40e5896a87ef0aac169802907d624ec4a1829d82920b8c14e88f087d70bdc0a983530a8a135a1cac44908d217121c9c4470afe0e6a17ac475089209641cd417b805615344934145801a000c115822f0191035e29183f7072605ec06b857f073d035e29183f7028a05ec155807700ea00a42bf80d712de250c077875b13e207fc4bd814384a208fa06bc52307ee05140bd857f0052035c49d81fb028605fe014813511e201dc03a800f159206f449b893d022a13120a1c02900ea0034001822f1592032449b80eb006a050c016848b13c6132424e40d78a4615fc0a2849505a60b7417a82e3038e05fc06b803912090bd60a2849505ba0fdc1908523026a0bd41ca852303f615241f581e10ae606942d643eb8afa06942ec4395828a148c03c807700ea003c1da828515b615240de83e507920844205823f0a3e16042f082010776261a17ac07900d2004400185430ab205fe16982dd01ae23e448282f10a25035e0258499091e12f4016829d01ae06b20bdc3930891051629183f7072616cc014802b128e0fdc2918395072225c407783eb005a) (ReplayFast.packedGroup 6 0x151a048c09102ae042202ec083004201720ebc3e503ae0c2456741c386de28ba015c01d037a070c0ee802a969b0b0c5104b4b8632105a50bc3f108b90fd61fa8a16969308ac4d881fc968f0a1c1a74b4582e2291a253c22f027103ce22080f3094e14d25a1c22b03f92d060e9849d05cd2cfe00d800b0191239e0b188e6967b0e9c1d083d4948708b45214b3b85860f9259cc0c703f92cde17282e900b7021402d4a8b83be2a2a12dc22904b5150616f8a7d00161502549c02314a52786014840f06120f92259c2e11525036e06d89e10059124e16e832c805f00bc0d484b309252cd61d083b696670f6c47641ad840206b2598c4550855082622d841f07bd07be0f7809b0411278e54881c487830b74333426f87c209ba04cc09913c5078e0ee830907b60b3400e81c482fb0ab417c414783c609340a3817c877f0f041df46e585560ab44c54681892a198a300c6010dca1a04056867c8dcb02a405586e48c0318142f680af0c011a661b88a2681a30094068450583060e6a24ac4950a0a1a6256ec009003a0a4a05cc0b90b71172e59285ca822b0c641c6404980920452547c28515b901ce0398071008200f45474b2f888e16ea596c03b007e111c0eb4ad1808200fc5684045808a0b6a595c041007e0f92594c01d003607c20a2c285028a299a593c01b06762c161b28b0506bd2c9601f804114212c8e14583b696430e94533452f84560742052c0a503e9012e297804a8d930b8c0aa46978d9202b434b42d1886a082a137c26f06b20b4258fc35906f5035e1b280d706bd279600489e4963b00840314b1b850a0d2a58cc02506952c5e048809506c10fbe1f78a4093db00fc0ee89ec922700a4205830f08bd23b60ee81c4854f0bfc15344cb88d62b8422f44b1872e021c1cd411591da244c08a8916814f0734053813482fb05f425884ca962b00640644b1381260322588ca9103792c3e0b08a34961b0c1c2764b0b9522273a07bc08f01ed2c26035807d06592c1e159835e9603001c5804b0582c6041a581c16701cd23ce01b803511e52c0600d829095ff007400d81f10a392bf6236839e82bf16c40ac8138812f025c0af4afb85f60bbc1c34af985860d922f0c36d06c115261b5854906bd09c6212836106ca09c42f04545860e0b2a286c4170a1a0eca1f9c54507e60f7a57bc2c906bd0a5e16f829695eb055c083400d824a055c083800d059d06860e081bd03420f7a1ecc3db07b12bce04282fd05be017400582ca95e30e841f04aef87e20f82576c0030b0d174e11985d295d7119c25b4ae9828a0eda23fc47f03590a6623a8298893b0f6c24e440788ca101a07ac08f01e92b7e2348ade95cf00944e480ca880f10b422d81df080d2b96234839a95c708ac224428f804a0a3a4f6c08713d92926054857087f30fe45244ae1847208dc0404adf86da0e7256ec03b00820ba256dc03d00820d92050c4210846028256cc5b9017616ea56ac157021d2b3605d8187073604dc04f834c841308242154aad817629e2552c283066e0d3a54fc447027d294e0208a52953707240e688fc8943040c2504a8f86fe0d8a333c06b0ccd057e0af80e294bf057c04b80e094af05840874a5384c6007a525c2630a8a0b2a487ca4b122e03bc4874a4b81da03c449d4a3f83b6071251cc26f059524860358920946f059c05049bf867a040c4df85e106c926fe1af8361059a040c4df4a2f82020d8250ec435133610aa4f1c09b085527561f283f50379274e059801e936307a40f5801e933707b44cd441180da01bc208499b83de007a4ccc3010655265618a838c93232ad40fe81e9003d263e4d2801f016a0d324c6c05905cd25ae4b5899f0fc5260618b899e92fb10dc215497582020d924b5c7b70f8e0c5c40b409381260254215495780de01f40cd424582b609124a8c22f03a1252e5228081009a04ea250c33d06c10ae619d82cc82a30b9c0a882b9094124f60a882e68f031e0431e80d9105924de07686c4925f0e5c1cf8371148924ae13082a4924b036414f8356924709cc007492180de0e0248dc4691496116a48cc323063a020248ac42d116524460b68043027d24362878abe921309fc1a7490584fa21aa47bc4670891212613c800e8a2b09f413d884889d313a428a48e988ca0d4c187840691cf0c1c1bd48e58a3a0a42468c32b010e04da467c31705a9215605683468b7b16f41b2466780fa0caa31dc46b1559186e04d80e48bff10c422e45278a16149a2fcc5d10be3008c09e4255815a09522f4c06f06fd13e627c83868bc30c1c16645d984ee0d022ebc31106ce0e1a2e9c36708bd174609c813d0106017a2e7c009003a0a3a2e4c281076d171600580550512148a2e1c30105760b922e0c3070612153a2dec30706fd16ee033807103362a922dcc03d007604f22d9c3a5034516c609c813d0106066a291c52305d116b61748085066116a603f837a8b430c6418a88548b2b14cc18b8a9e8b0702bc0fa408d886202322c0c31b133d153e232854e8aff05d41c4457d80aa0a1c175457b862a0e1a2bbc335069629e42b9c2630acf0094148455f84e6028c1a7455d84fa29d22adc08300b51416055861a877b0a7c21d85330a0a0ef22acc07b032513fe05685f084ab13fc12a455786420e722a7c42d08b515361378acc8a97011416c454985fa0e5a2a3c08500b9))) (q (q (ReplayFast.packedGroup 6 0x252a046caed01192aee5768aba950f2bb454342cf95da0b3a522caed148924d6576893493e72bb44f9408195da02024d2caed1349184605780ab0c212d7e13e8640969b0db4530492f95da11a449742b986da178415c836293af2bb423383f115320b0c5a68ba316c206dc4eb8b5e97470fc41618b4d133a068420f8ba183b6285a5cfc9bd078d2e761f8846713ee116c210841f08660d845418aee96cf0fc41b686ef07ae27dc210843315de2a0c2f04ac595da01f45848ac48a930db439b8b65084215225b1c423084e07a450b89cf15dd2d3e0e288ed03b61172587c3a7078d11be114846e834f008c0d34af783b606845118b0a8d3f288434f8aee9447108451c82f714450f9e1d383fd07cd2b962e983d4950b02141964a0594322cd248fc4410a5a1ed627b891e8f632d8c4e647ab85862c3c1b1401f95da0cec57b801e87af0db4212841f06be0f5c37747a795da281239bcaed06da2aa459386ef86da2a1234fc3ab0a89187e235844889b7036446a4225858629841b189ab067a041a0f1c2250f6a078c10e878e844b078c3c787b708d608943d38736871311ac4d541e389b61cdc0f1822d0892187c26d873703c608b43db846908ce0e243d6461f89b61cdc12587b70d3e11a45a782170c3d1a7e0f184db15ae1cda2c4c36d15c9078e3d587b70d3e1eb41b6846903c605b41cd41e396ce1ed43db87ab0d3e1eb42b184e108d20db426d87370f62093c119845f13ee118421087b306be29840f081e30a5e1bba1c4caed0f662d9c3da84db0e6e1ec43d58589087614d40f0850b0dde0e241c6852f06ce0c4417781d9037229844e6802306751a7e26d8737042e1a7a05fc0bf14f11a7e34f81750706092c0cb88d896cf136c10c873689b72d9c26d87a90f5a1edc3d387b5085a11945ce861f13b302b44ec81f4973b1e9c11087b496cf1e9c5b387b489b71e9c3da84db0442187a26dcb9d0f5a1edc3d387b5085a119426d4b9d8f5613345ce81f48f4f1eac3d387a90f5f2e742b847a78f621eac2d2843b0d3e14b427b834104e62cd43d7827d034a1e9c3778059156d2e760518a7896cf2bb43d587b706da16242168b2716cd137e26f838c95ab2b5409f4b9b84fe0d2a4e9caed0182274a2cac5950875026604c80e28a7f11d429f4b97972e07f24a6c0c5129a290a5ccc94d03f9285613d8a14972f10a41a74b95818a0d425c9c43907720f5209bc139071e04da5c8c22f00b207622ffc4690bfd2e3e11989f6971b26742128a608be300942f8494d88520d322c3c3df07ca0774588447b83b6278a177c2ef0f4e0c643d942ef862a0c6c3e14003803e000c2c3801e807b00f423d406585de01924a4c4470735251611f84a5049123d6019803911e90bde1ac830714710bce20a899285e30bc44a282f312910bc617b82f112992e2e5c5837a86770cf419d801e97170e04234845c92f300dc01c897897130e7c0ae83968ebb0e843ae8b5a964f11a408b839b164e0e5a068c0d1076d2e1e0c78088970b0c9c20e4b8391c60c5c0174b81875a06e41f042ed807e0bb25bfc16114752df6035807d0661175e4e685d714c12dee11786ae96f306e40d14b7784da0f1a5bacb1b084a299a5b4c1b913cf0eb40d149d9899a136a34dc2130d3512e604980d0826b073c1db8a7b07c90486090813513ce12e2499c45f0a160d9c2bf45d387fa290226dc50709b605dc4ec85d30711247e1a0891d84e62cd248bc30905951a0601d81d2892b125434086cb01521d7a3aec40114811a5e3a486b1015e1f521f6c69707da183a0d9c917123e06cc48e4697815202ac39d44b18962064c1cd46198106064a2fec5fd0d2e02ac054875c8bfb19842fe80af0c3122fe52486348eb725543ad89328ed31da434981750e9920f60bb81710d4d0fb61f686a3015a17ba1f6c0af07d91dbe3b787d08daf1b5c3a1476f8d5a02bc3a246d78d5602bc3e744098812074a334c15503a5147e28f883d0dae05c433446db8db61dbc44685a5117d278e211842913c52ce604e810c816302c405e801e964f021c5b442bf857e2c9a512c15d144926fe00c89be88e711cc4e04a1788ce285a479c22b16710a5e17e829687b30c241ec405d825e0172048c12301211b2601988f289170214364442f885e122a4dfc007137d0986130826b069d239e4de8a0b05cd1b96041815486bb0d7447346b781920334012832e8c7b008c13182e10521124e17e849283cb1b940f2451f8a3e05cc0bb86b68a3f147c31e4b73888214b428785710abe0eca274c4e91345128e55784a3156103ce06c80f296e303644a74a2786ea289a5b7cab914b915562aa834094b708a452d4a158aaa1232074c0e9142a0d325b6c0ab14c92dae0c3839c96d30c0c545455788e2155a5b3c36d0a9d2d96258832d072d2d8e146829300460b9a5b0c37706c60d7c0b0842108c52d7e0408375146b28d41b14b5d86ea100c25243a9874e0ea40e240218586035c19e80cb004a008455b4b5b87ca0f7c0ee840e91df04c412c8196839307340e488ee96b3084410680cc96af2cec2128af893a328141f245158a2a213413c8862875f2cfc1d789d1001203225aac3350586035c1a7426d84da0a822acc06d0ab12d4e1f8823496a310c422f453b8a76117a5a7c7ad02ee1e3a0d9c24d03652b3e17e82ca8a8f29541db41098042) (ReplayFast.packedGroup 6 0x27864f083e0958b07740de4aa587c20f8c02087a6951f00940654293804a0a4a509c1e503c51216242832c832b01b403d819493d70a840f2499188c210da462ca13134e153a43dc31510f51cde03f89ea8e6310cc39b4719918a078439846cb951e0a1436546199712186215cc8bb08660db43778a3506120b3415c801b020d1ad63908ac28d0f0c8c1cf42db8d0e02bc38c408d85b6023405fc79f0df60f3c0f0880e811b1ffc04686b5087a2b0c3f480bf0f9e235613d81e28d6b1ad416dc99111aa0b6c0468743154a19cc36bc6d70ae12ad614f88de954b0b6c488843d0a5a143c3a1857101462f9246ac8d51323085c04648d585b62354488c43d11db14b426687430dae07d246acbdd0f821e7c21e82db0a6a142c35587f502ea26540f1487181461c8216dcb910f820b6c0468137087a14b427b882d0f9d0b6e3e082db10d710f4296884389ee20b61a0881d84ee078a2d0c43d0a5a13dc1a142db811a20743e7843d0a6a142c29684f101762ba413987c1045e0f3c3fa81e30b42265448882da903b1f3c04682170e8620744388b73066a21aa40ec43d0a5a143c3ff8abf03c512b65a58115053a2bec0a484ac8b9307f440e84270b9120761ad81fd1692109c23e434386860d02403ca8308c111ee21188ed08f611723eecaa5172e0a2c4c847818f861dee0f086f08e4309cc537468f886226fc2154673951e2c845d88b1a86870d0c13980a3076e109c5a1454786b6151c5a18aa5051626c209bc673088e04da339c187017604e418280fc8cdb0a0c4d840b5818602d452a46498842045a304c1e10dfd17de553862e8353119c56b40e788ce2b8a046c77b0352039c046882d079e1c82046c0e70d1e06a4046843b0a5614042fb866d0ce61824324466d900e10ea2fbc08d0f02210c1ab829f1039039e3ee868f0c5e036429780e711a906a6347808d03521f3c2fb864916de19b2403c52b0a0203641ab81e3053e201a347c43904451846233841c89ff184427f868e81cf0394073801900f60712492c04d01011ad63a186b50ffd227e03d8ac49077119c4d6467594ce2a3c41d4609879e1c8414f835701b2182433a483b97520512390c72103c2227a0d4c77b035218bc2fbc43b0a5614040f18807124a1f722a3c22b156a151c0638b968a6310e41ea44798bee14c423c883a84d70a94135834a8a0b11a42824a2588e22e12137c30704dd26fe2118bca91df03ec4774909810e289247ac01b137d22ee2348bbc907f00d447a46d5866e24220ebc1d707c1151e1ad85468d6b069437d415f9406057a0d4c3cb07920ee435a883f117606bc25d848303c206a235ac08d17ce078c3a181a50df62e44220852d0a1e2dcc1d9833504f221aa2fbc6b50bee05dc36a4be797ce02345f0862f01521aaa5f3c08d0e852f862b8874297bf0e04258408d842e0232472c05103b1148e0058057004a148a046c21507922fa44728bdf06b608ac4098a09011a2e545f34b47885207e45a348e58792078c5f08bdf0792204c2188bed11ca0cbc3f44bed845607e45cc4bcb88522f2c2f048f384f609e4327408d84562ad413f8287136202341a48b4891cb23cc4724b7788a2114c5bb4beb885614741a4828e97bf0f2c5ef880e97d32f840f14bdf842a2f7a5f3c1970a3e23625a3c909168d2f963ff87e917c729645374be18ffe2dbc3e74bdf8df607843cf4b4783d22eac5a389b08c1307843044bdd90262f6e27e87e897b3111c0e84bd781ca280c19c834c97ab10c439b4bd3815e0d0a4a2c301060625125e8c17502292f3e02981d88d9710943658a54979b2eec53c4bcb86da2dfc08b4bc98216012252bca5702020db429d4bc7867604141b245a980f616a25e2c283131d2f0e5788a1108060b2a065c09301952bae11d83fb15d526ae23a89aa978326945d74b0786ce2c1a5d4c3a3074a2eaa12bc25104ad1b2e05a834e8cc7198c52486ca812f025c5d4432582ea265218fc325063e02025dfc06f00fa06625dec433047a0dcc22f43af875e2c4a0d0c1a107c52eee19a80d68bd301ac2f44bb9866a10aa5dbc9a514390ea60ed83a8976b08ec0404bab818e2eaa5d9cbb1069a0d2c13f80b097630cdc4d280b1050e0d421bfc37f02c60d925d7c0b106992c6658c834c975b05a40404bab816e000a593c469164d2ea60478048974f05cc08a4ba588e20c841cf4b9f85920f7a0c6c475031a096a5bbc16b010125b61ff8401010124fe49f80ef12d92d865cf8a4095ef266420e469f88ce0fc434f8a168a0b0dcc282469f95ee1a7a489c91308b92c9e593845a89fb11a419a8a790bc20db427e4b17962e1ada576c46102b601a2231c43107fa118a56ac06f00fa064a52bca57021e0dcc08b413d95aa04f22f8ca79069a0d4419c8337052217c40118ad48be317c41484acd8586174a0afca5f02bd09b6594826c92cb10942148b76826f2b344b280bb030e0d441cf839b00460b8c04f813689ff184427f42ed95da0bb201ecaed00790cee576833a964f2bb459340b195da02c24e8caed13a12d265768b488a8f2bb42a343f595da0fd2549caed15252a2e5768a8a943b2bb450e4a5595da2952265caed099527b657689ec95c32bb457043f995da0fe2529caed14a5263e576898e92372bb448d49b195da26c248ccaed12312646576899093372bb44cd494b95da)) (q (ReplayFast.packedGroup 6 0x8540bd844903f60d441a6828708420ce44d28aa5142e116c0dd84c282f7119c1f8840d083e10741f9866706560dec036806913e9046e106805f08ce11240fd8a7881e702ac4a6820d042a0f5c21f80ab042e05ec08d80f30785046e21d85350a161e6434e87910c3a2e9c3d040f388762b0c1398a6f0146046c0e086310efa03cc3ef411b84e629bc051843b0a6a142c3bd811b01fe053c1b3829d02e3078437b411b887614d4285852d095205c441e811b022a0d120bdc19702f60c6431c43d78156083402f8469087e08541eb822d018a2e5458085f914ae108c52143d7811a10e41ff83d7066a1a3c1ea443f815625340558215041a02341ff841185862f321ffc17b0f2d0f6621883fd03530ffc520417b8fd6078437a40ab842a083402f82170156119c0bd81a907b22b5c0cb847911b10f662338ad707b2065c46c883d0c4214e4311440d88ce0fc434f845a835305ec10a820d00be02ac10b81a9011a2e8c3cb808d1746065c46c883d0c4d05ee10a820d011a017c055846707e22d9c4f787e70f9214e43dd40ab841a085402f821702f602ac20687bf10d61f32206c469011a2b5c15b87e6815711a456b80aa856f0db45a687ab0c9102ae15b843b0fa202ac54b42b7888214b4206825d056d103634e861d16da1e4a0bdc21507860854106821702f608b420686310efa057c26d87de881b0854220852d04ba100637981e10f25097655c81e282f705ec12e43ff937a2c3a12ec25d07871e6c40081e10df1097612e83c307b31e4c29c879087871dec29c82b783c21bca12ec7c30a721f420bdc3c3011a0b4c01082c3087614b4287819711b2234c47084790766097415b817b09d50f0e3e486a516da189a1a2c1e10d0905c60b881e10c0d05c620681e10bd9046e0b8811a8633208441c88330d660c640b9832911ad017e02f83cf00be0d1410c8819100a003c139864514d20f0c3f743c584e62d521e1c1fb14dd0d1610a8219177608641a283c2877310fc296890d03c50d1610a83b9042e2b5c5978345168e290a1dcc21907720f0e41781e2877f15dc5e643b984321fbc322897d16a90d1610c86448687104451242f992ee25c44b782ab05f109ee306872f02ee137a133c63f0f0a1c1202fc219042a017c5dd41a38742068c5c2405f902e086440c805f087a14b427b826704f6253430483430fa909ee133821900be0f2459283a1166a09ec33687810a8e182213dc26700be0f241d08b350c1208ac0ec8a7b14c62d6c03e830f146a1fba133c2150f49070631881710d5906be08187a6834f1f54243881880bf086402f83d4829b09a429e83de818f08ac0ec405f818e017c11681a7029a2e442f8828c834f017c0a680c7018a2e44146405f829a031c1168219042a069c0fe894d051a2eec0f581e9084e08b42dc89a10586017a0d3c0c501820a4c14682671775053610a8219034e05340f180c7045a07f42dc8bbb1722109c211822d03b201345b081af161225b20d7c427084607941e18b60834f08540d382191775069e0a683a7018e08b40fe8423034e06bc1ff82ff078d06be11681fd0b7206bc5b88a7d135204fa0d7c02700aa2a120d3cb9703c5053606380a304322e541a240ab8d5a1f440558630821b1e3433c40c7842a086410b80c703c609ec5cc834d14f20d440fb822b0842109408689e50fd22d8420083ff037a13b450d410d869a0ce419b842508422e641158bd706a229e4143810d0bce000c0d181c103ce01fc4b2410d821a0ee45b0852107fe000c0d183d9103209cc120843d0a66139c31a87e3121e069c4fe883f05ce053418882b105361202063c2150432085c0fc81fb04f62ec40f18bbb018e0ee40f983a70a421bb40d181b9093a0d241df842b14820f1417082dd035d1276197834b166e10844de849d078d1e160e687848ddb2ea45cd8baa84f709ec0f144bb9202250c10086ec80bf08b402f8023027906be0d784bb090627ec32a4ac587ea107243ac26916e6007443a482f905e20624eac64316be191a4bec2731032003c402482f887614b42878805157e1f1a3c1c15901d1064e5c48193073d19c6338897a8cdb0a2c3364781869225f2322c1e3100a1f545b7881884f71ac43ea827b015618d22e8c7810f2116ee3c1863f0e0a1914417405f83d604f45b885d100be01ac08740b9817216ea160c3ab005700ac160488f80da01bc2074875875627521a2c1e304f7201440c87d504f60d12432c86510ea223a4d0c3e5158a0f7a43ac27704f621d2432c27904f62192325c9a10c951e363c680d91149179e04685e697632ec43f74bbd930a0ab44bf4bbb811a20625d8c577177527ae4f581e296e326c40158b7096e70aa4186826900fe06824eac9d507bd19c6155897e8cc3100c23046578cc219c4251865696e3109c16089b0857f0afc039800293c306f44f042c185820f922dec5bd06c1195632a8906951309a41868a6290a713b45ad484f9512253a326c3290c99099e133801b003a00ac5b9478591e203bc47c464d8c9a213c3c2864b16e1212e02783308c972164425831910a5191606c81c88c83192c32083190c892ea62148337175607f232ac2ad1205194632a866b062e19424d3c9bd134e298a32ac315063619525cbc1e5137a0f0c5204b85966a294c5084b7394a60f92590c2c501012bee2e486e503b1) (q (ReplayFast.packedGroup 6 0x83402f80610212011c05bc3f10c21011e0308217001608ac54e852f0372011c08c4063883e112c1ef4061801608ac0fe820d00be0b144df81eb042a085c0cb820d04320194072890f0c65011e59a80b715cd002e02381f90016083402f821900c6290c06080b300c223dc1ea40638016083402f88f700c6002c106805f11ee043408cc21907a90436106804700be281c58e821504320194162800b042e0f3c4d38a0908920ca40868197089e193413384eb177a093426f4047858a002c106805f042e0864032821503fa10a421181e903d604640d8894d01c2011c08d85b10cae243c092819b00da06f454d86fc823711a452b85e08233083402f800b03fa2d8c21180638432018c1ea4047841a017c10c804680c7002c59a83a1029a018c0fc8bea80c728141d08b35164a083410c87dd0231018659a81a3051e173c131843e801708b4223820d00be085c10c8065042a018c00387ed01ca072400583cf07e2107450b8b6702362e740f1828d0622064413d400b8392018c106805f0432111c004800b08ba273c57883d4801707240318007041a085402f822d00ca086422381fb0fda002c00481f7080a0c340de833f084a0cd41f283590a7601ac0308119004d0cfe2158ac71609072610a8065041a086410b805f088e08b403187ed000e0024210841f067e0f8414a81bd06da01b457b8063045a002420f821500ca083410c821700be001c3f6833f07c206f4036806103910cfe21083f108aa04341b0806100d6041a0bdc00b0012101420181bd05960f92031c22d03ee111c106805f042e0864032821500c605ec19f83cf07e2103420e8a1703c6116c3778165023628ac188827b871608cc432890104f6099a19fc17b03ee0864162833f167a2ee219fc1f704320b2616483d486330f841f183ab059505960b28b0308bd0b265158b34858b086403287ec852b111c4038360821b108422a836106be0c14086417b841a017c20f822d00c6111c10b821900ca08540e483cf07e22bbc20e887503c60f7c0bd811b173a0b2414a886508ae2c0c162417b841a017c1e781e3042e0864032821502f62b3c1be8319003a006c43289cf01ca0b1625d86708393083402f841f084207ec116821913662cd44d384b0821b05fc2dd86fd039207840864065842a0834046805f07b201920d8c377145d06ae162816b88060f7a065c44b089a113c1ef816b164102ae261845a80cb0194106805f01ce10e41ea8065042a0834046805f04562cd41d080ab0b9219d4144821703b22e4417081ab019502ae055821500ca083404683a1166a0d6c02f822b03f207642978beb037202dc53d81ab8362298a055c065042a08340468b35079e0d6c02f822b042e151c5a185cf139210a40ec852f152606dc531840301560134040897506560232097c6510c8102ae2a389c90456076457d8155091601ac07085470762071c48780ab1706168432f40ab8b42193a032c0ab079208340d580ab042a023459a806505022c9414489b1045a07f44e980b3034606ec10b805f15ae280c19f804f025e04a42598a6308062dda19fc0ab042e08540468b25166a01941408289136208b40fe8a030166068c02f8a09079e2b5c16983a1029a0ec4157840302fe114c1738499014e0b5647c88f1028623fa157c2d307be0b740bec0a71216241c0be89028357085c0558215011a01941d083cf035626741ff41ab8156019433a8215011a0e8459a805f035607ec54781b1889611220d5c215011a017c20280ab00ca19d4220852d09ee2cd413983a1035600644d081bd05c20b0c54d83410e2506ae0558215011a2cd4032828100be19d41d881f301ca06c419f82b7032e243c0d58483055d06c610a808d01562cd40328289164a0a044d881a307b60f3c58283fe816f0a0c5d54065815608540468b3500be10e4032894d0b9e272402380c10939011e59a894d0b9e08b4504821707420ec410a81fd0852108c2c38a7b008e0f844e781bd08ba01b403d819b153d011e11681fd084610a42c3811116662a6c0d8804711f901960558215011a085c1d08b35029a09cc1e7805f0762281426d81f903f6281c57380b7069210ac2248a09089611342278329032e0f7c21d82b30a5a13c41ff814f020e050427584df03c62ef432a824d014e00cc03282d489d725dc4a98143130d137e4b9817d12e1136e0558215011a28141d08b35029a0f3c592805f087204643ee844714f2136c511832b8656298a26dc439042a02340558b3507420f3c0a68a0509630d3408c432b87d21fac0f185950f75046610b805f042a2724072811908d2136c19580110962115458683de8023147400844db88d210a4211858704c626fc1658b0d00fa14ea08cc329032e243c0f186510caa24b44b98119008d12c65b2807d096113161658b0d0cc112765c28a53087f06f42028a6287e72e1c040402b8f4e00ac0014345868a2caa1f3caa5007e1e9c5cf800287af1e9c1eb842b003a26e21ebc7a7000615341ef83e5080a06f21e3c92103250d3e1878b5a868b109456d432b80be0adc02f81c188d21522079c43107fa0e9c26285ff06e60f1c11f89bd03b60f9a055c215041a023405580f303820c66106805f08ce0fc410a8b6714d227bc0fd840d0842107c1a78a4b07bd070610a820d011a03cc055811b041a017c54c846707e2) (ReplayFast.packedGroup 6 0x11c04e80df07422cd41e4814d079e02c206fc46b0a9102760bd804708d6027422440b1865201de0f1807711bd02760238b35079e0a0c2358251098a0caa02ac2c3133a2d6c187807d1469011e023808d166a09cc02a828500bf10e40d34047811a0e8459a80550502068c23e8b25008e012e161899d167606e4001833b06ca298404e8b30808f02341e4843b07422cd402a814d0346002c21c822301d6011c02588e503b20b845318449024a114c0a0898311d625fa025c08d074214b427b8b3500aa0f240a683cf050a068c13983b1026a074c0db804b00be02c416e8b7d14c608fc08589ed12c502c65a082ae8097015404683a1166a0a140d18135088e10e40058223164a14140e981b7123208fc0f44047811a0e840d1805508fa2cd41408b250162000c21c800b044603ac1e4843b0a5a13dc254814d050a09cc02388e503b2010c170805f14c61124092844b08a2050406f809301fa05b408e803509ae27c41784047846602341d081a300aa11f459a8281164a02c400184390016088c075843b0a5a13dc1e7828505a6071c1398447026a07dc02f8047140e03ec016c2d5009600b2023c04703f2046c5be8499179107e61738b41057a1174230842106ba28dc1bd41f7811a002c1d081a300aa2cd4142813503a606dc2238233164a10e411181e90a0a24620f4c1d3036e0b9c5a082bd08c20dcc1f940b1966a0a141d081b9032204d40e940558162023459a8055039b110429684f704e60d043ea41ab8fc61edc14f880c816302c40468b350742068c21c800b00aa0f3c1e48437177206ac0498a78835707c40dc8b81111e19a2058c7ef00ab0f241e781ab03820ca40468b3504e61104296853309ee139c0f4808d166a068c0e3805504e602c41d88b828357023459a805504e6110429684f706821f22058c3410f7101561e4808d166a09cc1e781a3035601540588af107d207340f3c43b0a66139c0f441cd887614cc121841703c62acc18d87bc816310e40058223035602340d181b9164a2cd414180b114f101561e7833507422c8c59a8a0906da293c02a817f03a60e3c3728ade8357068c04683a116462cd41418bc300162c940dc89a508722ebc11141a387920f3c0d1843b0a5a13dc0468b3504e6079c0d541a3839a108c214808d0742068c2c382c307fd068e0f381cd088214b427b81f9034607dc44441f983ce023459a81cd04e607e40d1c9bf034507e6220852d09ee0d040f5c71303c220920f3c1cd084610a40468b3504e60e8453385870566079c0ce41cd839a07ac0468b35087614b427b8273035507de43685d910a106ae1a081aa839b02341d08b35039a05340fc81eb04e61104296853309ee139c12181fb068207dc46f41fb868202341d081fd041a0fa44ce81fa841b078420b881b0636209a0fdc1e311be21fc0fd888683fb1c5438887070b021c5a0e6c1f903d6068e0468b3504e610ec29684f714320e840a681a3039a0d0443141a3887614b427b81a303c60d0446f885d10c207ee1dd83bc83f3002c1188a0883ef2244440829f1099068e21d852d0a6613c4121808d03ee0fa453182b3119e078a0bdcb350742173c4e481a3080a05ec0de8b84839b10ec29a850b065207e40f181cd0ca907262888b4b056607220fcc6890e5a1c0c192870883ef2acc0f141eb887202341d081e7086e2ee43f741e78016023459a83a114ce08c450484410a66139c13981e7179a0ffa0f3c2b303ce07a63e187f70fbe20244d187b283cf110429684f103c6233c2e841d7837225420e4c3e914c506ae414889503c21c720d1caf114c606f403f84ec833b10ec29684f10d621bfc2a587c6832306e40eb415f886601ec11e89128043246401082cf073d0496592810882370c0c180846082270fc421881a88003097c0008112818303042244109880a100c04040c1803e11441f340b995222d3a059c57f02ea0d9c5c7824e80cb0fc451083df083e0462031c36d08d20e5a02fc3410d45015614a8af08017002c1e680651022002c10683d900bd002e10c800a80432464173400b8016083402f400b80ca2044010800b1722083410a800b004208b450480b908920424032806300aa0304059802b0f4e00743f682c3133a11441b1812905262ada02ac22d03fa08b42148423084e07ac5b8858700aa0b0c09e4063842a002c010822d1412085c0af80650dfa042405c844907622cd41d089a705020a244d881fd0166018c1eb82c3133a11441b1812302521e1431940638896018c17082ae82132534010c0210211043623383f115320c7c20e404788462ce4023804880430434115800b042e019408d87ed10220b0c01081fd085207ac582411b80ca002c1ad822b168e07f43f6833501ae0b0c408411988ce01845d080aa821b08540058065021a1fb45d18810821b20543d181e10df90426032881881cf0f1c1cb40cb90ca078a063c9e100fe214a055c46707e202ac50b4047977e011a062cbc304c62842023c19d008d002e032821900162042030c1e71376117202ec23f1225011e29d815b08bd002e106805f0432002c1158a9d0a5e031c0dc81b7008e0134029806103f2017409480c50166274c0738ae30f4e281c06582c880c308640058065041a017c11581fd0852011c29781b7153a031c026842700a62d240d5808103621fb2023c00b018e))))) (q (q (q (ReplayFast.packedGroup 6 0xf143f7407380b6085c36b89c3044e07344ff87ef00e60b0c29281d111ca015c0db81b9057e0cec0878a610102248c2e1421780b6270c3a4405b80b6085c10c81a50ae2028c00787210e5108660d281cd0dea13bc10a421780b61d0c0e6843d0a5a143c106821594b22d5202dc05b034a15c433f80af0de5016e10a8743039a003c139843d0a6a1cf4285873f0586273455b85d700b6109400489a0842b073410a81a502e21bd415b82db0ae108560e687430e920adc39e420d8e7a07f60d286f483f72b0c13989cd0d5507e60058047039a1f9c0fd8571014629e402381cd03f107ee02381cd0e810496212812483f302943a041f188d207c20fbc29f131107c645d84330212116c25b83711769073600583b9039a1ce43dd800f10e215c20f4c00f04e615c40518a6f034a1caa0f3c3a71439075e1b3823308c507361dc81cd0ae21ee405786a0839b002c39c41c983c21b9a0e0c7e514de1f2a0d1c43b1586078c13c8738833f194c32d82770c8d064647989d482f7069437f4179887a1ad445a41718ae21c74057868a82a71d7c29c8754829b296419740c181821fba0a0c1a50ecd04f61a68b1906962c040644137833e11ea087c007021d04d6212826e823b0cdc5cd411b874204d2087c071178d007e4ed801e81eb04441f640c1962e29e2058c50f016206943858abf0e1d02c63aa8abf0ea5029635485a50f99027613c81e281330c445b5404787920116052809d01320114023859f028210cc3f4828305162a8c4cd88f514aa2ee204ec099001601143a182110bee1f3a04cc0a50132011c59a83a1029a011405883a10866119c575809d07e20f7c22d82f7135a2c42023c04710250266060846901320f3c2a487e881b703d4257839a8183204c04cc0a5008a2c9459a83a1026e011c2198a09117608bc1e780c105160a0c04c899b041610ac09e8b26818311a408d4047966a0e8459280a50182011c0eb810e818b0dac1638a4e808f2cd402383cf087a14cc273827302f21c644b587b68183073459a40a5808e0f3c05284410a6a142c06087c10f3e203c3fa8bd10d55029606080a5023a0112060c045014a10cc0b88047164a2cd41d0828b0506266c2158bb9134a03140dc840d07fd02960058045018207fc220852b0a0214b4266874311461b7c4618857053e0294524835706aa054c06d40c1808a0e840b88b25166a0a0c145899b079e10f429984e704e6002c060817b16f22f0440b88bf0eaa1d4c3b989810ec105ee0238b3504e601141e7800b042210f429984e702f21c64060817b032207040d181e28383078438741a393022924332419183c21ba20bdc775149219ea0bcc1a3108d05c60b8800b008a1cec2b886a304220fb20b8c00b123e1d0c2d286aa827f033430b88d2827b271c09dc2f707bd04de1088044824b288c1ef411d85721fa206fc007018604f2017c2ad005d030636e86e10d761b3c35f8317053e178a023c20f008b011402383eb0119011e022804701822cd411781d107422c940dc810e8183030459a83cf04e6037c3f581250879030602280df023a10e4023822f079e112459a8b2508ee173c4e48bcf0181047621c8047008a2cd4592800b138614941e485cf139204da022c045023a1fa2022c045023a002c3d78742808b002c06f811d011a092c3a1843d0ae214b429a84f10a16078c37d87cf0fea1f0413b8044823b0f3c09d8b3504e6037c1e4843d03ce14cc27385d102f204740b8413b808e08a430f800b079e037c1258b35087a09cc09d85b5027e10f43fd811d0f8d04fe3fb843d0a6a142c29684f10e6621f4022885a827710f43ba8755023a1db2087cb231789037e06f810f13fe0232087c13f01be011c1178a09079e002c21c8b25166a0e840c889ab02aa0f24429807d0ae2028c0bd813b094e014c087801b131e272209fc0df008e08bc50489af011a055459a8449165a075c21d852d099a002c21c81f501460f2409f817b830e088a09fc22f094e04fc081813780a610dc57f800281bf04dc3f4817b026e02341e780de833b002c3a1417b902604de023800b087226ac0ce81c102f604dc11141c18fde06761e781c1079e067440b41a3908a208c40f89811061067659a8273087614cc27383c9101a1f1c3f189810f6d05e63c8878f0f2a26043ce415580161d220a0c3b7016b02d457441258fca1eec08ec533048614b427881c8818f10f429684cd0d2e07d204ec3f115e1011618a89950af601140a480f102f1011e023809d0436002c063874313861b7c5248676818f011c04e83c90a4a010c1e783a1166a0554037827313862d6c15984410a5a13c416c87c6813b0274063804700161d0c2b8821b0cb9031e1e780c7013a203a063c0c7013a1f02063c0c70652078c18b88e2818f031c08e809d118d0476063809d09fa22c2063c3c9018e027445a8879023a09cc53780a300162f8208ec43b0a66139c46181e31302228a063cbdb013b0f3c59a83c9013a0ca41d0814d00ed02760238475079210e404e8437079e2cd41d0800b023a173c4e480c7135e27840f8806d00fe10ac196875d06b209641ce40c7879e0e8404e8b35023a173c1e480c6823b0f2421c8047166a0f3c04e811d086e0e8419a8587056609cc0ce411d85060e84429811d14c60df42a28a6a823b0c0c1878a6a823715240bd409d879e) (ReplayFast.packedGroup 6 0x115453182be81fb03440b384b901f9041e046845f1191012e025836d1775034654382ed1715029e0ff83b701760a04533847d00162e4416983b104222d64164861703da000c0f780a7126e23c2016c01108920f3c0168a67076e074c1e4892b0176002c5c882d3076208445ac807706622df403680d103da0b52068c227172208440cb8a6716b20edc140847d000607140f7804b121e042c02485f4805b0f240e983b712560f3c16983b1005a2df4173817f02f900b60e983d114ce0edc224822717220f3c00880bb050209cc23e82d3038e0b1402581b9036e0dec0858003047e00b4068804909322d0423081a681a32dec21d852d09ee0d04360402d8016023c06680eb11de00b2008c3b70892089c53383d117220f2400583b100fe01bc03e825f03a60af40e28019020e034416b89e3011a2dec008819900910046224807d00fe089c11f81d3038a006405d8919041a05445a0899100210b5e00582d304220b5630b82c9814e232a15ec2bd097e298a12fc07d00de0edc1e484491256089c05d828114ce11f41e88b910016071c1d8811b039e0b8c162821116b2266c2d980170326000c0f7890f005e097c28f8298805f24b40178926858b089c15fc08d1021092619a824882e702a40b9849085770b741be849313ca0a345808acb14f10ae640c807310090a9e1808bac81e307fc07580d901ca251c2608a0712e203c449340e592560a94153801b01ca213a15bc74f0c2a05dc3b542af80122c5214cc971055a25ca14ac169150d01561448b350b890106058808c807700ec02082e680972cd414083c907422cec4ce82c3009601540db8145131909b613682a0851f01b4035823e8517056c0ae84e2850725bc155897084f727144cc427792ae1262137c06d143d099e4848b2684c70f740e941458606103a022c145008909860fc87ec84bf13fc321404b874211f40254251956a078a127c1390101092e13482a712560b92124c2c31609068e1d081a2845b19cc023422b850a0cba05ac3b5016908a63a681770c2508660288088842f2cfc1304215967e1b520f6c1ed16d108361b582bb146907ee0f68a9113cd07a613c84e9157d030e08e898f050e030c1a840e9858203a20e0c3870a4e105a08acab7022a212c4e641af937a239c17441a38586161a0c0c64b117221ec42c416394c2267459d8af90bd2058c176417190ce0a7c43b414986ea020209cc327009e054200fc1b9003d04ce1918051170d037e11e831e817b014c06f402780ae02f41438026821f119c1f88a95142e116c0b4831e817700fc340407380462e44058808d00e602ec21e852d0a1e008c08782c3083226742128365083604b452c8ab6821f002c106405b8842109402d40bb801602c421c80bb044504060c0818b020102ee05d80730046061c5d240bb8176008c058808d0afa01cc21c83cb016e10dc087800b02e1043e1a282c3066a25d42c381af0b790406223813305ce010456240bb80e602c404680b7087a14b427b81e3091a1f52039c0231722002c0588439044601cc058808d00460ec405d8aad0586001416080e9063a0c8c08783a707b22904080836f12d903a616187b0817701cc0118187029202ec07e80e9060a059c4a481388293078c0058148831b0d3c1ef4073801602c40118439031a11dc4d68073031b02c404683d9021d05ee19a82c30a322be453081030f4e267422a8586829311042968ab9042a06943ab40b1801602c200fc4a1003d045603f82bd03420af4082c30305c902c60118389004602c4082807282030b0c4ce810112da2d6a080c2c302020d8a082c0590a4902c60588389004503fe0d183b90f722a9c31040b18f8e03fc0588817088214d42858533048614b427881c70496041414e811505ae2d2c17d814913bd041608287fa823314d42858533048614b427882d70959043e1d88530820b008c0c680ff00461cdc0828169049201b4196853e820b1cdc2a984750532227c24240ff94b6008a063c1a50de502c60588a5c80b7046457740238016008c08280c700b602340e680ff0ae202bc051800f04e60d443e440ff887a14d42858571015e028c15b810f001e09cc4e680ff0381043e007827316aa1e4a011c0c70046016c04681cd0d5a1a9415b843d0a66090c0fd83110d4e105c1f482171395041602d80c7011a0734346873d087a14d428582b7001e09cc39f8735139a03fe0ba8a50818f016c04681cd0e9215c4087869680e705ec3a44023839a016c046802313ae05043f2843d0a6a14dc28584e100e602cc352407380b602340e689d70f2d008e3f7805b0046073404682c3087a14b42548073066a293c57c80ff02c628c417380430f4a1ac449c87fa80e7031c3a4402380b6073404680730fde2aac1908471058611244e682e7004601440e7841d16ae274408283f480e701cc0f48219087a016c0e6808d13ae14dc27085350a161c8c34180b30e01086602d808d039a01cc0f489d7034a10f429a848f0a161d2c3b180b30d210856220852d15721c4a0f4c073039a016c046814187e212d2039c05b011a0734039814103d21ba20a0c43d0a5a143c10a8140842f0d9c5c64179846211220b8c1410e5501ce0f1843d0a5a01cc0b886e880e7069455c875e80b7002c02d80731386085c3a18571014605e210bc05b00e607344e1810f801e)) (q (ReplayFast.packedGroup 6 0xc445a5800f04e61cf44e68738807b02c40d2800b16a61d0a010c01d075a06e41f0891707c9005e0368694801b03ac06c829f01ca251c50189268003111c57189ad000200340ae828b018100360108227088e26b40cb8ad5000200342ac8017059e021c22389ad044e00f407380df07a20efa01ec44715c62cfc00d842d05960bac01280c904c6024a010c227088e2b8c4d68ad50042000401e828b002e021c03b403d844e111c4d68197069a10941a88a79001a1564073837d07be0f3420c81448043085c1504001801a111c4d68227032e020c00083ef007a01c4555832100421322038c227088e26b401e8083032e01c404180010832111c4d683cf001a2b8c1ef8425027900f600680830002089c22389ad032e0fc425a81068003111c0928001001a020c572803c824b00f422389ad044e065c00d8260820f089c22389ad032e006c0068ae314c6049409e403d8106089c22389ad032e00f4038cbcd01cd00f61138447135a1564122808315aa065c5718391157a26a45ef821500e205645ba8107050e00f40ad41078266015c1744083801a111c4d6822701062cd40948001032e2b54276801b1031020e0418227088e26b40cb800d07b6041c0be83d5096a15dc0af417d886a06a20afc00d07b6111c4d6822715aa065c57184b5147204f2041c15f044e074c22389ad0106064c0cb4167804620120afc447135a089c0cb8abd15e6074a006c447135a089c2ac8ad5032e2b8c00687e9029e0dbc16781d314f2071400c86b682b70f545a882b8807b266c168821307a9003601e800d0811055e00d87e8829b0fe420e402f805e18da06fc46d089229e419a80df0821051e31a812b8c5e04ac0a383d10c55051e0a3862103c6189c566862504962ad4316414783c60ec40a382d304f2189c2aa83bf0c45051e09583d3025611944d686310c0604ac23781e10c3904ae31a80598c660164315800b0c1e04ac31185a50bde053430e80471722180c0a381e10c61051e02c8146829b16941c485ee82570164315812b0c650166319800b0c1e10ec296850f00b2053431340598c4610ec29684f717a62abc2f78621034a180c1178059098e189c0a8c01b0209051e1e7862a8267012c1a8412b96ea011a029c025167e032402985668043156456a832102ba0e040c9802105860d0a05ec22f0179036e03e812a811f023c06d412b80fe2512022c0a307920112094c001008d049e2d287ca82170cd45378ab716aa04a457c410582361f2c082810b0ff2110429684f7068224743fa411b82161fe408287f5022f0e84081410580161cfc08587f90ae21fc4005873f022e042c3fc8105023618a409386a7015e1f2c0d286f70b2e1fd40f68bb2824f06945c886f68237002c3f8810b0ff2045c39f81a50dee2e4452486a68217084c0854117822e1fe410981170ff2042e1e6810a822f1eb43de88490fe1042e11087ad0c521fcc3bb80b90fb104163d6807310921ef200dcbd5003501a62ab83d480371624398810506da11a400d842d051614ea00dc10500362d9c15f401b80d20db4271801a81f317f4011875880d3056c082852906da153c00dc3d5020a0db4234801b06c60d7c0ab84210a75006e082836d08d201a43778461084217845418af102162bb40c3800b08d201fc57a801b059a03e4504410b820a0db4034854f020f002c1114069879e2aa4184817f00d22914083808300160414234844903a608c2083caa906da00f454586490bc101a6184846900d2101421085e1020e26b457a801b00020b32083c0690842178400581051412049c118410586da0bd2081ca67008d03f657f856681f3000411840df82562be205cc29f01e1029e1b98aeb126902861d183b681372e44023409782ea291c2208233126614d204acaeb08ce107406f84b68117297c581861b06c101a61b686ef03be045a031c37f06f1014e1da8092809703340648095069500be32c81750be500b6232842d0a9e130c22e402982060cf457c401f8516066a008c22f03b20744029801e80030f4400883a110222dd41e4801107422e441e78001005a2704014808d001608445ac8495126100b61e48011076a0e941d0841f17220f3c4e1808d02be002c01684b7122601b40ee821116b2005c30b81b2805b057c11d802d00d2102c1848104800300441da83a50742107c21283e90002117422d802d011a02e4500402d817605a411d8a3f03a601441538081060e0b92000c3c900220e845c883cf10ae0fa41d182a5076a0e9420f8427038e00040e98525011a0ba41758a3f038a0bf4108820b00da01ec2ac833101c6025c17c86710706051a000c0bb079200441d08b9110ae0e8c15283b500160b4c02b8a550116079416f8449044e073c046897904222d6424a89290002249a008cb91079e0f240e383b108fa299c1db828101761124113892b002200b408d81cf00a20b8c025808d133616cc0018063001608445ac8495005d018e0af8433010210ac11d809b06d1012e016844914ce046c1e88810805b00441e8802d014e002c1db8449044e088c09981d301760a0423e8b910096060c07d80f9157602040db81b50006018c085893d014226dc0834063811a060c07e82dd00c6232207ec2e7072228d2025c13303a60edc22482270176299c5c883cf0792002c1cd839f05ba012c11380fd086e) (q (ReplayFast.packedGroup 6 0x1fb2049c4330126032e019808c8127016400d89148117016400d87c880b3022c065843301261f3404580470866022c019808d079e032c3c987cb00b2222421d85350a1603641c681e102ea1c4c5c886c081b30c6c0f140cb811610cc04980cb087614b406c88430f7d004629a850b053a0d9c08c81f903c2004437c40e5905a21a206cc4330116024c20f80d914ba037e27b849b068103662198033011a01643f340cb811610ec29684f714fe107c1db408b8116032c02c80d88197041406f83cf0196036621688108197039406c80df0862107c1f883df04d210b4218880b051a078c065898903d205c2072c42d01b2037c218880b083e22f41f883df04d20a340f180cb03ed037e21683290302238a06cc08b085a220c433881d085a22842168867083e036445283cf07e222741ef82b30a86078a06cc341085a219c21084fb09ee13cc2838511160e0a72045c42d116610b4445842d113610b405c88ad085a10c440589a704a1016620f8421133a11545304049900606943a34033811601641c4803316ea0122019c00b00661cf402c83890742040c01986a5087a14b426680330b061f2202cc20f006602c43f3403380160e2402c80a3006610e410d820f14f203e2045c38903f1016610d838900b20d9c019801b0016083c058843b0a5a14d4266850b020a051c0fa89dd0d250166235808b00b203640c4825b0466086c55080b10066158c24487790256080c3ed40d981b2276c2358ae10996118421081b1021103661638a4d16b9022e23580590116117c11c822503f1022e02c842114c207e202ccaa1006602c43ff404980162442019c21b008e0e2400d80df051211ac22489c30092108410784d300b2156c129845f06b200cc173405981b20e240458058809303641c4846b0892037c1da80490866022c12c80598872002c066890f00b10126023838901b2037c2358449001603344e1842b034604dc072825316fe0d941708049153619f4300857081cb011c1c480d901be11ac4e181a3026e112422f837714760d94170800b019a096454d86010365037e06c838900162cd409f40d98456011a04ac419012902d605a810280f701ec03f823707f618ea063c7cd018e1cea018c03108fd03261778104818327a403e80e281770f4c048c0910f9202e650a81e281230244110862681230874048821303c61fbc0758465085a05943f583cd118a03243eb80bb0f0e02e445340bb81d60c6c0bb80bb053e1e2c06c894f04ee24ea05dc99304ee25c2048c21301d61fbc3f581e3085a2f5c1e680c9018202ec593803103c61fbc46280c9018202ec21680df128e03b4077892712e202444da896705e6264c0a589970626127c22c84bd035a2ef206fc1e305560ab406f88990776143206fc03101d6078c3f7829b053e1e2c06c894f0902099c0b7893a819320ac3bf80b9106d03060f0871f0dd602e4393409f910a1694368406188d204a202ac06d00de252a020cb4103f100e6005873c806f011c02a86cb020500d60bb87ca806706544f94031806e29740608031006a16740198599050a2cd2019c0350062143c52c859d02161642018c0350b1601042b2803709e216740188039006607e40018a77069501062ce8037034a045c2cc40358b1a027c020858b001615bc5c8803480830184064859d008200dc2b2803d034a078400585750af21d1419080e880c3159402081e100c21ed42ce40c98b3a01042b585b703c2171c2ed8ba30bbd027e04f82d3019200da04fc4f1013e1632020c037008210f204fc039006629ca01ac4a9006a00cc06f40418b0a010404f40df823e158204fc09f0b3903260238598813f00dc0588599006e14b41d08103076e09cc538858c8083083c2c240378b2203040208585006e027c4a084ab099e07d42c180a314f2163204fc1510b4d00de2b085a30082032401b4061879e16fa01bc5a701be00c401a8037085a119404f85c101ca039c271854f080e0184364895f020e0a3c5458955024a15044ae8385020904963648035006e0fc414b895d070a16ac2b481e10ba9041e11e810680c30f6c030410783fe00d401b86c9059e081c3ad40e781ca027c06f846501ce041c01b803512b21b240e58955049a1612083c035006e039406f809f01ce1b24092854112ba11644b081690b821194216800b00620dec0838271009e053420a85e4820f04d42158205006e00d44b08b29085e041a092c09f01be03940738459006e00d44b083e1006a00dc1d381078b3609a41dd895a81cf1704232842d00c20f6c1a98169163e2c2a072c09f06ba138c2038161042608fa04fc46501be027c0728039006a25a2072c12d0891027e232842d007200cc01b88fb107e018407284e306a6027c0df858681cb00cc01c803711f620fc1098a8281bf08bc22284488193164400d85a6808308742f5804100361732020c5a7020a168c02080c1801615ba020c3890ac200cc0b9821f0aa100861dc803d00e61bc40118093016201cc020822f15b2000c491834a80070ce419a8337004202f4001409383c62dbc1dc80730f71013600881b7009a0ddc0a4408384e6042a01ec00b034a1d240d2800b0e7a002c01e8735007a0414220800b0e8614d428581e10e8a2e741b38071870e0c4405b403d887a002c058823507d204140d2803d0e8a14cc1218743082e) (ReplayFast.packedGroup 6 0x1cc01e8061087a14b42668439000e136401381ed07621b5405289a5016502961c98b2a800f01841d88439000e14841ea4007810607cc04f80a5042a01cc03083b1087202a400383390167079c1ea40a9813e0294124800c814b027c01e822f03aa2a740dc80c2813f027c1088072813f027c05240a785860032030c073042200f45c880a700c2104400640a7841e01ca052c005010607cc24a808314ca00143314061800a020c0f9849505a6104c0a38a650f260184351408380161d0c0058749087a14b428780050766020c00640298052003204fcb91007902661af800c812f053c006403d8132025c01e801b02a902660d28097801610f4296850f099a1bfc00286e3001a0cd41d9855f03e9024e551817b0821018621e852d095201845a2408d91ca07e2038cb7b08910186126812080bf0d241494039879a2312019c619073d008e07a86a3015a1a32010c0210196204a010c0110742040c59a8273000a017a008c00b00660044010807301fd0086019801103c60084051801100e600cc002843d0a5a13340fa8152804300840118187000a00e454080450a721f1a022c0050fa900e60398849000a1ce40d2870e806700cc008801b004100ce0068033011a00440118021066a070c0628aa3004602343a481a50dfe26b41178bd903b206dc492401180661e6c3bc8039008a00cc40281e3087614d4285807100c2044404686f9100204145c887bf001a26540bb801080c320ec37c4039808a00cc0388805007202340f181c7087614cc27380611532044c02d834b04e61f6c08287fd134600340bd87be80c300cc030409187e20372022c8050037006c0064039800a2012019c0b100662012006c039001a02ec3f3403987a20032007c22f153a07b4061400d8fd200e43f68045034a00343f786f5001e08bc54e80bd1412008421e81ed0a5a2694287808194b20d2a022c7e70fda00343f78037001d0036006809104421fb2006c081001a051c0228211004502460068146808b002c00680450eca08b43074045808a1f9a006c1e3001a1fb43528a490071020600287ee801b003436683cd0da60a7c078869a801b02041e6821301520f4c1e880910f12225c00688a881030f4c005809107a21d92038c1ff00461e6c038800503f207fc0468081004610f429b84e10a6a142c05b8321023602cc3544081972607fc01187fd03fe02340fc802300e22b343f3407183fe059a023c2ab03c501160228570800b001421e800b001e23b2002c00f000a002c023807100460292038c0230e81015623383f1142e02ac22d81db016e288413782c30b51011e00781f90116011c5758a99021d011e0028439008e0f52002c00f0066002c00283cf123e1f2c3c9843b0a6a142c39d85710ede1a8c27a87a8808f0f2400781e3008e10f429a850b00aa067436c8033000a002c00784390116049c2d2879302ea025c1c6846700e10156023800503c600cc04580550f961e4c0408093012e119c4494093801e0f2c3634055887a0974296404783c6011c21e852d00aa2ae4002843d0a6e138429a850b07fa2b44007803301161f2c3c9884901021f44575810f01661af2040c033000a1e4c3e5843d0a6a142c007831b071a05d43514055887a14dc27085350a1600140f1800f006610e4005809300aa04143b4869301021d32049c033000a003c21c800b0f961e4c3618175010302cc1c6807186361b6a02ac00f14ca02bc3544047808e003c01181f9159a027a023c00b0066003c0118005020a1da43a68a4703ae0cca007c08b008e119c00783f108b60d9c21e85350a1600140388104808f003c21e852d008e01545c883a101be1f44019840080ab011c00580551722031a02ac00f008e00140058105090e09cc26e81150081011e02a8005001e011c0198081045e2a7402687bb0a721f9a040c3c3087a14b4287803d15621bc2030c80103c21e6a02ac00f00161f242c78047018e013611781d1009a0762007c00f01360152007c05517221ffc00787cf04fa1f0202ac00500aa1bec01e87fe80ab00cc05f40519176006c02a81f0800b001423489ad000a006c019806103c6014421e852d0132020404980a715721c92053c033003606940f088348103006c0058080813300cc00d81eb00a1024e00d80cb006610f459a8273154e1bd429585010a66139c00d81e308d2078431c80f3105620dc2848093133d0146028801b0fd501860308047000a006c2e587e903e201b4191892e810307243a540618016006c02040518116018421e80510a59018634c8469003600cc06583f1142e050422d831906e60a3c0684051803601442c98aeb1176022c34c83cf000a006c48d8081014e018405b8487120a22aa030caeb1176006c086813880a32bac45d808b0d320f3c002801b00a22aac087824f12350146287888503c62afc42f400588d200cc002800b02f1010639e81fd0fcd00160fc801b08d201840198157000a07c41918051011610f429684f705d60264119804108b90266139868702da291c1a0879280c30184011800b00361d94011801b013d022e02c808b003600e2049c3670131022e04580e701ca247c04940e58866016400d80e701ca01cc3f340e581ce016423480e5135a07e2072c0e901ce022c02c801b087614b427b80e5034a14e438640e9808e039e02c842d0036)))) (q (q (ReplayFast.packedGroup 6 0x840304011802200aa010ca7509c9004601480050022029c2e9401180260f52007c0290055000e0038098800301d40008003004e270c0154003805607cc0228069020a003c008802100e20004014808b000603641e484f900820d9c252830d007d008600083890055003e0198020800300f40158001001e001403a8011015e0fdc15a8273015e00a400d80a705d2010c24b8104800301d4015804d000a009c00081a50095000601482c1004e01040d28001151200fe128803e809b2e440144033802600aa014c0050026006c01483a107922cd402680c906520a8c02088dd00b200fa014c0010052002c019807b0946004203dc007013a0ecc28b84d503ea028c1a6404d809a05aa03cc0a7001901de2b3834a80eb002c0194071801e02bc0084069803600aa01dc03b033d008e011814680cb001c1a640578806013402b820880c30ac40f1405f855a078a02dc27503c5016614f81e2801b0d94006405786ea003202ac0131225007e00d801e8093099402f403b8762064201bc1e303561f54123880480270f4c0058013079e011401340138026119c0244013802600dc01d800b16a608c447b403b806e0fc401d80911532004c05b809500aa109409d4055806e004c01d809100ae015405b8a99012a006c50b827b01ae0f7402c4057806e00ec50b8a99002602dc048809507e2015c1ef82f700b30814215405780aa00dc00980b71532025400d803b012209ec180851b084a0f741b28a3d03fe243c3624055806e004c05b8a990076024450b8aeb054e02140e9403b8866004a01bc3d30009004e1e9801b000a004c01b8ba30076107c0488a17016e2664028c257051d00ee5d1801b15de00ec0de826f016d00ee1f883df17460f3c00d803b142e15dc02c403b95de06ec00c83f107be2e8c01d845705ee2c4201dc01b012201640a78b9d14b62a3201bc013000a0fc42338037081a107c57783df00760074567841c8077006c0de89cf0b5227da01bc013000a2a641f8801b006e01e403d81a1021e0df4210834b00b100de00283f108ce1074009800500ca0df4009800500b6006c1a5808b015616a40484013800a006c23980b7006e00ec02a8421083e0164009834a8077006c333826f047e09ec4fb4037800a078c05b831108e60f3c00083f10036014413780ab083e0f7c159803b072a00da01dc00507e211cc05b801b00a209bc055841f07be0acc0f183cf0002015c2a1803a80af001402881e3079e00041e5804103d200a2028c467135a275a026c2c700190126088804880970f24000c001100501260008070808b000402440418002202a01fc0010fc100f600087a2807700044334037800221ba019c0010e8d00ae0008818805300043e2402780021bf2010c0011029004600087d2801f0004357400580022042001c28101410006002800f16ea0044001800f0002001403080930ffd004602080018002003e00781f88003009c0008043035e01da000c0270042004410880008023078c0d786548003002c0078005000204cc013811d002200dc0f18045000600cc31e8479032e2f3414c824b00ea2834560803c804f0014000800f004e0b745e6800c804f0014010800f001608440994001800a004401b800f0042078c0228003004e0a1c02b8b1905d60ba41a881af05fa1124000828308f2074c191808f07360a541b44011800a00840148435165a0044143827f1336003c223800b005600ec07b8b1305a20ea40e8403b800a00840078b2d00220a1c13f899b005200ac223808d006e01141a6833903b2122c01d82d1145a243c0a3403b83c6003c0228003018212bc071815905320e6423c402b84220082014c447006e0084108800f0496078c022800308720f5420d8a6908f2065c14c4011888e00dc0028003002200a447b810b115d00a601b8531000a008400881ed165a111c1d3811d176e015c0ec4011800a0084007800b065e0d4429182110095003e02880030ffe00840078421083e10cc014801080270b7453640118022058c00940298042003c21a8051087200a453483d48053003c2108005009a00a4098834c8053111c01084350056008421a8433083e0044014839f05ba0632015c01100a210e40344029802229a45d283210201004e028803c801f00140038011000a00840078005004200440268287002600a40154013802201440228003007e004c2d7856d00762a940f084190bb900ae0fd802a80e7001c1a5404d801a0cbc002403796ea0012008c005002201cc00d800d000a00dc0408045045e2b640268072810300140108073086600dc040840d07e22bac0488a27066a06841a585730c7a0d7446880b68103011400183c280e701440304037806e01460088004808b083c010404180160102002c005010201cc21e852d09ee011402885a501360d041398b350dbd0206010800500e60f3c40b820f010200143d24081800a1822039c00500c3000c4024051800a055201ec003115d00de00187fe802300dc55180b4800f0cd4006400383c610f4296850f157e000c10780b08007001c0e683b1002210f4296850f00c200f4117800700a22b643e080030101014600387c1007a001c1178a9d00a21f1a030c045000e10f429680050aba1f1a003c43d0a5a13dc0f1848d00c2001c041850f0f9e15c40518be280c31fa4003c083013e) (ReplayFast.packedGroup 5 0x6601787fb006202a400c803300ca00fe5038011035625c40a1894680630044017804d03561e0c3f1806501f6003431a803d100a251c4c4820101aa016c018402f80c200fc0328011009a00340174041860228c41e08062807f01940308a07127e00e602281468067282c0198a0c801b00940058039001a0a1401f81310132112201fc00b01f60244029403981f6048c289400d80220264048803900160d2401280fb001a029c2248131075d00e6005834901f615cc02b813c805300a4032403780aa25ca01ac8d510a900760098329012a029c020401981260e6a00ac98500be25fa004c047003a00f4002803500b200e401e8005006a01140058015001202da00ac3230151002601e8005006a01ac0368011003200540048037011e025402e4037809e00e401e8005006a00fc0448005007a0aec01b407b812a11240328ac9001d00de01e800500e600d6037801d00220aa400c8add142600dc01a832880ab017c4b84039810e01bc035806d003a006400a800900720a840088a13007a00141488055011e025400d8045008e01ec02ec9ad00ba001c3d380a70b0d015601c800b00aa027c0c780b7855e019204fc04500f5015601c806f00aa062c0c289f915a60d34014c029012d01560488007152100e6043806f003a00f456e89ea806f00740088037012628a401c4037802200f400d80b6806b00740088a29007a2b7401a808f006d00d601e809f06622b740088b7d00da02640238081093200240058045019e0384487863500aa029c01a409f85fe00441818301013e02de56e803680730c2c1cb4033866e0d2a015c0330055000601c8000816b00cc1e1401f800200cc00f402d806600b400040b3806609da058c033056d0176019805c815f00cc11440ab918a0002054cafd000102960198956814323a4000409f8a9e000204ec3530001026e019823081331114000409588ca0002049c46d000102462218000811f10b4000408d80661e52045c0330f25021601986b8810700cc4204081806608fa03dc033032d01de019875080eb00cc3a6407180661c0a011c0230d8d00a6019802880d300cc51940618066090202cc00700ee019202bc1230019009e5078026809b24ac13540238066002c3c9804b00461f2a025c01b0fa9011e1098000804705d40198045019a0e0c0cb80231199011611080008087000421680db11d1010602b8034807f17a4001402180b20364010403d87a2000201ac5ad065100ce10e8000805f25ec023897e80571e4c01a802e8053048c0cb4011879a0002007c007001a2c6c15d834a800b0f4c000c00f002200041428b350009009e4de80028043)) (q (ReplayFast.packedGroup 4 0x1f3412a8038801b000401e8045001d001e000803d008a02e404580070f9603640d2800d02ee00ac3028b91001f0a34194803b1315003646c80b311c50026022866b003619ea003c0010095000e001810500361d22001c005008a183c023800702ee00243a2800f07060364001805100d20cc44b94009800200f43b880b90ebd001e000803d00ea022c46a8001011600f42aa807480070264048809d08be0fa41b381c0800300f4001800b008a0004003801b020a183c0098009003e00345098273002200dc05880af02ee02340108076801f011c03f807d01020282000c0010005003602380130036010c19840098006002c023808f00de09b40048a130022003a004c003011e002c023806701322bfc03280fd001a00940048015131e086404d8448800f0044003400f8006011c009801b0086005c00e840b0059001e00180ab000e005450982730006004c003800f1722019405181f509a2140c1d980b4802b000c009801b16fa01ea007c0070006004c00d8065002a2df4069800e802b000c0038065008a02ac005808f14260a1c02483af0a2601e2003c003008e023c005807301fa0192001c047008a00640018383014a27e4014400380e600bc00c838300c202640038065004e00540208449012e000c1e08ac8805f01cc0328027007d) (q (ReplayFast.packedGroup 2 0x26b4042400f801e069401a800100462e4438d400f80022234460801b13b222da006c001000600240038005007a00344468873015a20741a3400d800200f41468005000e145446d40098002001c002803d008a000c32f866f001223540d2838307ee182c2fd8b91025e0032003c0050006001c0008003007a) (ReplayFast.packedGroup 1 0x1600040048007000a0264048803d00060034007808b010623540d283f700e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18688 : (runProg 6 (evenMask 217) (s18688,get4 s18688 0) p18688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h84 h93 h100 h107 h108 h110 h116 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u122 := (R (R u61 (R Z5939 u44 44) 61) u108 108)
  have u92 := (R (R u61 (R (R Z6555 u28 28) u44 44) 61) u108 108)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have u4 := (R (R (R u61 (R Z6015 u44 44) 61) u68 68) u108 108)
  have u18 := (R (R (R u61 (R Z6387 u44 44) 61) u82 82) u108 108)
  have u19 := (R (R (R u61 (R Z6435 u44 44) 61) u83 83) u108 108)
  have u24 := (R (R (R u61 (R Z6519 u44 44) 61) u88 88) u108 108)
  have u2 := (R u18 (R u4 (R u1 Z38 1) 4) 18)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u8 := (R u24 (R u7 (R u4 Z340 4) 7) 24)
  have u17 := (R u19 (R u18 (R u1 Z814 1) 18) 19)
  have u23 := (R u24 (R u19 (R u7 Z1135 7) 19) 24)
  have good : Claims4 f s18688 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17),(R (R Z5574 u29 29) u93 93),(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17),(R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17)⟩,(R u19 Z1358 19),Z2864,Z4768⟩,⟨⟨(R u71 Z333 71),(R Z5758 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1744,Z3326,Z4927⟩,⟨⟨Z629,(R (R Z7012 u44 44) u108 108),Z629,Z629⟩,(R u71 Z2012 71),Z3716,(R Z5239 u45 45)⟩,⟨⟨Z788,Z7779,Z788,Z788⟩,(R Z2453 u107 107),Z4358,(R Z5439 u53 53)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5600 u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 (R u84 Z1440 84) 92),(R u121 Z2956 121),(R (R Z4815 u29 29) u93 93)⟩,⟨⟨Z436,(R (R Z5812 u53 53) u107 107),Z436,Z436⟩,(R (R Z1813 u100 100) u107 107),Z3388,(R (R Z4968 u29 29) u93 93)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z7146,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z2070,Z3828,(R (R Z5281 u53 53) u107 107)⟩,⟨(R u65 Z856 65),(R u121 Z2538 121),(R (R Z4414 u29 29) u93 93),(R (R Z5518 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5640,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1601 u93 93),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4838 u100 100)⟩,⟨⟨Z483,(R Z5861 u63 63),Z483,Z483⟩,Z1903,Z3517,(R Z5013 u45 45)⟩,⟨⟨Z705,Z7262,Z705,Z705⟩,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z3895,(R (R Z5334 u29 29) u93 93)⟩,⟨(R Z1073 u93 93),(R u116 Z2644 116),(R Z4594 u107 107),(R (R (R Z5538 u29 29) u53 53) u93 93)⟩⟩,⟨⟨⟨Z297,Z5712,Z297,Z297⟩,(R u65 Z1689 65),(R Z3261 u125 125),Z4866⟩,⟨⟨Z540,(R (R u61 (R Z6659 u44 44) 61) u108 108),Z540,Z540⟩,Z1957,Z3619,(R Z5055 u63 63)⟩,⟨⟨(R u71 Z745 71),Z7342,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2344 u110 110) u125 125),(R (R Z4067 u29 29) u93 93),(R (R Z5389 u63 63) u107 107)⟩,⟨(R u24 Z1197 24),(R (R Z2767 u118 118) u125 125),Z4698,(R (R (R Z5557 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5578 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1377 92),Z2873,(R Z4780 u53 53)⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R Z5765 u45 45),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,Z1757,Z3339,Z4934⟩,⟨⟨Z647,(R (R Z7031 u44 44) u108 108),Z647,Z647⟩,(R u71 Z2019 71),Z3760,(R Z5255 u100 100)⟩,⟨⟨Z798,(R (R Z7799 u44 44) u108 108),Z798,Z798⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z4376 u29 29) u93 93) u100 100),(R Z5482 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5616 u63 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u126 Z1542 126),(R u121 Z2963 121),(R (R Z4819 u29 29) u93 93)⟩,⟨⟨Z452,(R Z5823 u45 45),Z452,Z452⟩,(R Z1817 u107 107),Z3452,(R (R Z4973 u29 29) u93 93)⟩,⟨⟨Z683,(R (R Z7159 u44 44) u108 108),Z683,Z683⟩,(R Z2077 u100 100),Z3854,(R (R Z5288 u45 45) u53 53)⟩,⟨(R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20),(R u121 Z2548 121),(R Z4422 u100 100),(R (R (R Z5522 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R Z5660 u100 100),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,(R Z1605 u93 93),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z4845 u53 53) u100 100)⟩,⟨⟨Z487,(R (R Z5871 u53 53) u63 63),Z487,Z487⟩,Z1914,Z3546,Z5019⟩,⟨⟨(R u7 Z714 7),Z7275,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2171,(R Z3971 u63 63),(R (R (R Z5339 u29 29) u63 63) u93 93)⟩,⟨(R u24 (R u18 Z1077 18) 24),(R u116 (R u84 Z2696 84) 116),(R Z4630 u45 45),(R (R (R Z5543 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5726 u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u65 Z1698 65),(R u126 Z3293 126),(R Z4885 u53 53)⟩,⟨⟨(R Z545 u107 107),Z6893,(R Z545 u107 107),(R Z545 u107 107)⟩,(R (R Z1975 u110 110) u118 118),Z3658,(R Z5207 u63 63)⟩,⟨⟨(R u71 Z751 71),(R (R Z7384 u44 44) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2426 u63 63),Z4227,Z5397⟩,⟨(R u121 Z1270 121),Z2825,(R Z4726 u63 63),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5582 u29 29) u53 53) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 (R u84 Z1428 84) 92),Z2877,(R Z4787 u100 100)⟩,⟨⟨(R u65 Z418 65),Z5780,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1761 u100 100),Z3355,(R Z4944 u45 45)⟩,⟨⟨Z652,Z7052,Z652,Z652⟩,Z2030,Z3778,(R Z5268 u107 107)⟩,⟨⟨Z803,(R (R Z7819 u44 44) u108 108),Z803,Z803⟩,Z2489,(R (R (R Z4391 u29 29) u45 45) u93 93),(R (R Z5510 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z5624 u63 63) u107 107),Z194,Z194⟩,(R Z1547 u93 93),(R u121 Z3055 121),(R (R Z4823 u29 29) u93 93)⟩,⟨⟨Z470,(R (R Z5832 u45 45) u53 53),Z470,Z470⟩,(R (R Z1839 u44 44) u52 52),Z3472,(R (R (R Z4978 u29 29) u63 63) u93 93)⟩,⟨⟨Z690,(R (R Z7169 u44 44) u108 108),Z690,Z690⟩,(R Z2081 u100 100),Z3861,(R Z5306 u63 63)⟩,⟨(R (R (R Z1044 u17 17) u23 23) u29 29),Z2560,(R Z4466 u63 63),(R (R (R (R Z5528 u29 29) u53 53) u93 93) u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z5684 u45 45) u100 100),Z289,Z289⟩,(R u92 Z1633 92),Z3245,Z4852⟩,⟨⟨Z491,(R u61 Z6151 61),Z491,Z491⟩,Z1923,Z3568,(R Z5030 u45 45)⟩,⟨⟨(R u7 Z722 7),(R (R Z7287 u44 44) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z3995 u29 29) u93 93),Z5349⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R u116 (R u84 Z2707 84) 116),Z4654,(R (R Z5548 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5739 u53 53),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u65 Z1704 65),(R u126 Z3304 126),Z4892⟩,⟨⟨(R u4 Z557 4),(R (R Z6913 u44 44) u108 108),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u7 Z1990 7),Z3672,(R (R Z5224 u29 29) u93 93)⟩,⟨⟨Z770,(R (R Z7470 u44 44) u108 108),Z770,Z770⟩,Z2435,(R (R Z4260 u29 29) u93 93),(R Z5407 u63 63)⟩,⟨(R Z1282 u93 93),Z2853,(R Z4739 u100 100),(R (R Z5566 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5586 u29 29) u63 63) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 (R u84 Z1435 84) 92),(R u116 Z2910 116),Z4797⟩,⟨⟨(R u65 Z427 65),(R (R Z5791 u45 45) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1767,Z3375,(R Z4951 u63 63)⟩,⟨⟨Z663,Z7081,Z663,Z663⟩,Z2044,Z3789,(R Z5273 u53 53)⟩,⟨⟨Z808,(R (R Z7837 u44 44) u108 108),Z808,Z808⟩,(R (R Z2502 u108 108) u110 110),(R (R Z4399 u29 29) u93 93),(R (R Z5514 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5629 u45 45),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1589,Z3071,(R Z4830 u45 45)⟩,⟨⟨Z478,Z5850,Z478,Z478⟩,Z1898,Z3498,Z4988⟩,⟨⟨(R Z701 u110 110),Z7185,(R Z701 u110 110),(R Z701 u110 110)⟩,(R u121 Z2119 121),Z3866,(R (R Z5329 u29 29) u93 93)⟩,⟨Z1056,Z2613,(R Z4554 u107 107),(R (R Z5532 u29 29) u93 93)⟩⟩,⟨⟨⟨Z293,(R Z5705 u100 100),Z293,Z293⟩,(R u92 Z1644 92),Z3257,Z4861⟩,⟨⟨Z503,(R (R u61 (R Z6335 u44 44) 61) u108 108),Z503,Z503⟩,(R (R Z1949 u46 46) u54 54),Z3613,(R Z5043 u53 53)⟩,⟨⟨(R u71 Z736 71),Z7334,(R u71 Z736 71),(R u71 Z736 71)⟩,Z2332,Z4022,Z5376⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z2758,Z4682,(R (R (R Z5552 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5749 u53 53) u63 63),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1724,Z3317,Z4901⟩,⟨⟨(R u92 Z578 92),(R (R Z6942 u44 44) u108 108),(R u92 Z578 92),(R u92 Z578 92)⟩,(R u7 Z1996 7),Z3710,(R (R Z5229 u29 29) u93 93)⟩,⟨⟨(R Z779 u8 8),(R (R Z7674 u44 44) u108 108),(R Z779 u8 8),(R Z779 u8 8)⟩,(R Z2448 u107 107),(R Z4283 u45 45),(R (R Z5425 u29 29) u93 93)⟩,⟨(R u92 Z1317 92),Z2859,(R Z4747 u53 53),(R (R Z5570 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5575 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2865,(R (R Z4770 u29 29) u93 93)⟩,⟨⟨(R u71 Z362 71),(R Z5759 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1746,Z3327,(R Z4929 u45 45)⟩,⟨⟨Z632,(R (R Z7018 u44 44) u108 108),Z632,Z632⟩,(R u71 Z2013 71),Z3756,Z5244⟩,⟨⟨Z791,(R (R Z7783 u44 44) u108 108),Z791,Z791⟩,Z2454,(R (R Z4370 u29 29) u93 93),Z5441⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5607 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 Z1443 92),(R u121 Z2957 121),(R (R Z4816 u29 29) u93 93)⟩,⟨⟨Z440,(R (R (R Z5813 u53 53) u63 63) u107 107),Z440,Z440⟩,(R Z1814 u100 100),Z3422,(R (R Z4969 u29 29) u93 93)⟩,⟨⟨Z679,(R (R Z7148 u44 44) u108 108),Z679,Z679⟩,Z2071,Z3829,(R Z5285 u45 45)⟩,⟨(R (R Z859 u82 82) u83 83),(R u121 Z2541 121),(R (R Z4415 u29 29) u93 93),(R (R Z5519 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5643 u53 53),Z247,Z247⟩,(R Z1602 u93 93),(R u116 (R u92 Z3106 92) 116),(R Z4839 u100 100)⟩,⟨⟨Z484,(R (R Z5865 u53 53) u63 63),Z484,Z484⟩,Z1905,Z3521,Z5015⟩,⟨⟨(R u7 Z707 7),(R (R Z7268 u44 44) u108 108),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z3907,(R (R (R Z5336 u29 29) u53 53) u93 93)⟩,⟨(R Z1074 u93 93),(R u116 Z2645 116),(R Z4614 u107 107),(R (R Z5539 u29 29) u93 93)⟩⟩,⟨⟨⟨Z298,Z5714,Z298,Z298⟩,(R u65 Z1692 65),(R Z3263 u125 125),(R Z4867 u63 63)⟩,⟨⟨(R Z541 u107 107),(R (R u61 (R Z6675 u44 44) 61) u108 108),(R Z541 u107 107),(R Z541 u107 107)⟩,Z1963,Z3620,(R (R Z5194 u29 29) u93 93)⟩,⟨⟨(R u71 Z746 71),(R (R Z7366 u44 44) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2345 u110 110) u125 125),(R (R Z4068 u29 29) u93 93),(R Z5390 u45 45)⟩,⟨(R u24 (R (R (R Z1203 u8 8) u20 20) u23 23) 24),(R (R Z2769 u118 118) u125 125),Z4702,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5579 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1393 u83 83),Z2874,Z4781⟩,⟨⟨Z387,(R Z5766 u45 45),Z387,Z387⟩,Z1758,Z3351,(R Z4936 u63 63)⟩,⟨⟨(R Z649 u93 93),(R (R Z7033 u44 44) u108 108),(R Z649 u93 93),(R Z649 u93 93)⟩,(R u71 Z2021 71),Z3762,(R (R Z5257 u63 63) u100 100)⟩,⟨⟨Z799,(R (R Z7808 u44 44) u108 108),Z799,Z799⟩,(R (R Z2479 u44 44) u64 64),(R (R Z4379 u29 29) u93 93),(R Z5483 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5617 u45 45) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u126 Z1544 126),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4820 u29 29) u93 93)⟩,⟨⟨Z453,(R (R Z5824 u45 45) u53 53),Z453,Z453⟩,(R u4 Z1822 4),Z3454,(R (R (R Z4975 u29 29) u53 53) u93 93)⟩,⟨⟨Z684,Z7162,Z684,Z684⟩,(R Z2078 u100 100),Z3858,(R (R Z5291 u45 45) u63 63)⟩,⟨(R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20),(R u121 Z2550 121),Z4443,(R (R (R (R Z5524 u29 29) u45 45) u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R Z5661 u100 100),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z1606,Z3242,(R Z4846 u100 100)⟩,⟨⟨Z488,(R u61 Z6031 61),Z488,Z488⟩,Z1919,Z3548,(R Z5020 u63 63)⟩,⟨⟨(R u7 Z716 7),(R (R Z7279 u44 44) u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3974,(R Z5344 u45 45)⟩,⟨(R u24 Z1079 24),(R u116 (R u84 Z2699 84) 116),(R (R Z4636 u45 45) u53 53),(R (R Z5544 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5728 u45 45) u53 53),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u65 Z1700 65),(R u126 Z3294 126),Z4886⟩,⟨⟨Z546,Z6895,Z546,Z546⟩,(R (R Z1976 u110 110) u118 118),Z3665,(R Z5214 u45 45)⟩,⟨⟨Z754,(R (R Z7430 u44 44) u108 108),Z754,Z754⟩,Z2429,Z4231,Z5398⟩,⟨(R u121 Z1271 121),(R (R Z2848 u23 23) u53 53),(R Z4731 u63 63),(R (R (R Z5563 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u92 (R u84 Z1429 84) 92),Z2878,Z4793⟩,⟨⟨(R u65 Z421 65),(R Z5783 u53 53),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1762 u100 100),Z3357,Z4946⟩,⟨⟨Z653,(R (R Z7064 u44 44) u108 108),Z653,Z653⟩,Z2036,Z3780,(R Z5269 u45 45)⟩,⟨⟨Z805,(R (R Z7823 u44 44) u108 108),Z805,Z805⟩,Z2490,(R (R (R Z4392 u29 29) u45 45) u93 93),(R (R Z5511 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5625 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1553,(R u121 Z3057 121),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨Z472,(R (R Z5833 u45 45) u53 53),Z472,Z472⟩,Z1871,Z3489,(R Z4983 u45 45)⟩,⟨⟨Z692,Z7176,Z692,Z692⟩,(R Z2082 u100 100),Z3862,(R Z5311 u63 63)⟩,⟨(R (R (R (R Z1049 u17 17) u23 23) u29 29) u53 53),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z4478 u100 100) u107 107),(R (R (R Z5529 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨Z290,(R Z5691 u100 100),Z290,Z290⟩,Z1635,Z3246,Z4853⟩,⟨⟨Z492,(R (R u61 (R Z6155 u44 44) 61) u108 108),Z492,Z492⟩,Z1924,Z3569,(R Z5031 u45 45)⟩,⟨⟨(R u7 Z723 7),(R (R Z7289 u44 44) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2207,(R (R Z3996 u29 29) u93 93),(R (R Z5362 u63 63) u100 100)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R u116 (R u84 Z2710 84) 116),Z4662,(R (R Z5549 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5740,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1712,(R u126 Z3305 126),(R Z4894 u53 53)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z6920,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u7 Z1992 7),Z3675,(R (R Z5225 u29 29) u93 93)⟩,⟨⟨Z771,(R (R Z7479 u44 44) u108 108),Z771,Z771⟩,Z2437,Z4262,(R Z5411 u63 63)⟩,⟨Z1288,Z2854,Z4741,(R (R Z5567 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5588 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u84 Z1437 84) 92),(R u116 Z2921 116),(R Z4798 u63 63)⟩,⟨⟨(R u65 Z428 65),(R (R Z5794 u45 45) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1770,Z3378,(R Z4958 u45 45)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7110,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z2047,Z3818,Z5274⟩,⟨⟨Z809,(R (R Z7843 u44 44) u108 108),Z809,Z809⟩,(R (R Z2503 u108 108) u110 110),(R (R Z4403 u29 29) u93 93),(R (R Z5515 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5632,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1597,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z4832⟩,⟨⟨Z479,(R Z5857 u53 53),Z479,Z479⟩,Z1899,Z3500,(R (R Z5001 u63 63) u100 100)⟩,⟨⟨(R Z702 u110 110),(R (R Z7198 u44 44) u108 108),(R Z702 u110 110),(R Z702 u110 110)⟩,(R u121 Z2126 121),Z3868,(R (R Z5330 u29 29) u93 93)⟩,⟨Z1062,(R u19 Z2632 19),Z4562,(R (R (R Z5534 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨Z294,(R (R Z5706 u63 63) u100 100),Z294,Z294⟩,(R Z1656 u88 88),(R Z3258 u125 125),Z4862⟩,⟨⟨(R Z514 u3 3),(R (R u61 (R Z6615 u44 44) 61) u108 108),(R Z514 u3 3),(R Z514 u3 3)⟩,(R (R Z1950 u46 46) u54 54),Z3615,Z5044⟩,⟨⟨(R u71 Z739 71),Z7336,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2334,Z4030,(R Z5378 u53 53)⟩,⟨(R u71 Z1169 71),Z2761,Z4683,(R (R (R Z5553 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5750,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1726,Z3318,(R Z4902 u63 63)⟩,⟨⟨(R u92 Z584 92),Z6976,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u7 Z1997 7),Z3712,(R (R (R Z5231 u29 29) u53 53) u93 93)⟩,⟨⟨(R Z780 u8 8),(R (R Z7772 u44 44) u108 108),(R Z780 u8 8),(R Z780 u8 8)⟩,(R Z2449 u107 107),Z4294,(R (R (R Z5427 u29 29) u53 53) u93 93)⟩,⟨(R u92 Z1326 92),Z2860,Z4748,(R (R (R Z5571 u29 29) u63 63) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5576 u29 29) u63 63) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u92 Z1368 92),Z2866,Z4774⟩,⟨⟨(R u71 Z364 71),(R Z5762 u45 45),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1755,Z3335,Z4930⟩,⟨⟨Z638,(R (R Z7023 u44 44) u108 108),Z638,Z638⟩,(R u71 Z2016 71),Z3757,Z5245⟩,⟨⟨Z795,(R (R Z7787 u44 44) u108 108),Z795,Z795⟩,Z2463,(R (R Z4371 u29 29) u93 93),(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5609 u45 45),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u126 Z1539 126),(R u121 Z2961 121),(R (R (R Z4817 u29 29) u93 93) u107 107)⟩,⟨⟨Z446,(R Z5814 u107 107),Z446,Z446⟩,(R (R Z1815 u100 100) u107 107),Z3430,(R (R (R Z4971 u29 29) u45 45) u93 93)⟩,⟨⟨Z680,Z7151,Z680,Z680⟩,Z2072,Z3830,(R Z5286 u45 45)⟩,⟨(R u18 Z882 18),(R u121 Z2542 121),(R (R Z4416 u29 29) u93 93),(R (R (R Z5520 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨Z267,(R Z5646 u63 63),Z267,Z267⟩,(R Z1603 u93 93),(R u116 (R u92 Z3115 92) 116),(R Z4842 u100 100)⟩,⟨⟨Z485,(R Z5867 u63 63),Z485,Z485⟩,Z1909,Z3524,(R Z5017 u53 53)⟩,⟨⟨(R u7 Z710 7),Z7272,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z2160 u41 41) u44 44) u58 58),(R Z3939 u107 107),(R (R Z5337 u29 29) u93 93)⟩,⟨(R Z1075 u93 93),(R u116 Z2647 116),(R (R Z4618 u63 63) u107 107),(R (R Z5540 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),Z5715,(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23),(R (R (R u7 (R Z317 u3 3) 7) u8 8) u23 23)⟩,(R u65 Z1694 65),(R u126 Z3291 126),(R (R Z4875 u63 63) u107 107)⟩,⟨⟨(R Z543 u107 107),Z6884,(R Z543 u107 107),(R Z543 u107 107)⟩,(R (R Z1971 u110 110) u118 118),Z3653,Z5198⟩,⟨⟨(R u71 Z748 71),Z7367,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4199 u29 29) u93 93),(R Z5391 u45 45)⟩,⟨(R u24 (R (R (R Z1205 u8 8) u20 20) u23 23) 24),(R (R Z2770 u118 118) u125 125),(R Z4711 u53 53),(R (R (R Z5559 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 (R u84 Z1422 84) 92),Z2875,Z4782⟩,⟨⟨(R u1 Z389 1),Z5776,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1759 u100 100),Z3352,(R (R Z4938 u29 29) u93 93)⟩,⟨⟨(R Z650 u93 93),Z7047,(R Z650 u93 93),(R Z650 u93 93)⟩,(R u71 Z2022 71),Z3763,(R Z5260 u45 45)⟩,⟨⟨Z800,(R (R Z7812 u44 44) u108 108),Z800,Z800⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4383 u29 29) u93 93),Z5506⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8) u20 20),(R (R Z5621 u53 53) u107 107),(R (R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8) u20 20),(R (R (R u4 (R (R Z162 u2 2) u3 3) 4) u8 8) u20 20)⟩,(R u126 Z1545 126),(R u121 Z3045 121),(R (R Z4821 u29 29) u93 93)⟩,⟨⟨Z456,(R Z5826 u45 45),Z456,Z456⟩,(R u4 Z1825 4),Z3469,(R (R Z4976 u29 29) u93 93)⟩,⟨⟨Z686,(R (R Z7163 u44 44) u108 108),Z686,Z686⟩,(R Z2079 u100 100),Z3859,Z5295⟩,⟨(R (R (R u19 (R (R Z938 u3 3) u17 17) 19) u20 20) u23 23),(R u121 Z2551 121),Z4446,(R (R (R Z5525 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨Z287,(R Z5669 u100 100),Z287,Z287⟩,(R u24 Z1614 24),Z3243,(R Z4847 u100 100)⟩,⟨⟨Z489,(R u61 Z6111 61),Z489,Z489⟩,Z1920,Z3564,(R (R Z5021 u45 45) u107 107)⟩,⟨⟨(R u7 Z719 7),Z7280,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3990,Z5346⟩,⟨(R u24 (R u18 Z1088 18) 24),(R u116 (R u84 Z2701 84) 116),(R Z4643 u45 45),(R (R Z5545 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5729 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u65 Z1701 65),(R u126 Z3302 126),(R Z4890 u53 53)⟩,⟨⟨(R u4 Z548 4),(R (R Z6897 u44 44) u108 108),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u7 Z1986 7),Z3668,Z5220⟩,⟨⟨Z758,(R (R Z7457 u44 44) u108 108),Z758,Z758⟩,Z2430,Z4232,(R Z5402 u63 63)⟩,⟨(R u121 Z1276 121),(R (R Z2850 u23 23) u63 63),Z4734,(R (R (R Z5564 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5584 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u92 (R u84 Z1431 84) 92),(R u24 Z2888 24),Z4794⟩,⟨⟨(R u65 Z422 65),(R Z5787 u63 63),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1763,Z3372,(R Z4948 u53 53)⟩,⟨⟨Z654,Z7076,Z654,Z654⟩,Z2041,Z3782,Z5270⟩,⟨⟨Z806,(R (R Z7827 u44 44) u108 108),Z806,Z806⟩,Z2500,(R (R Z4394 u29 29) u93 93),(R (R (R Z5512 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5626 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1586,(R u121 Z3059 121),(R (R (R Z4825 u29 29) u63 63) u93 93)⟩,⟨⟨Z473,(R (R (R Z5834 u45 45) u53 53) u63 63),Z473,Z473⟩,(R Z1893 u45 45),Z3491,Z4985⟩,⟨⟨Z695,Z7179,Z695,Z695⟩,(R u121 Z2115 121),Z3863,(R (R Z5327 u29 29) u93 93)⟩,⟨Z1050,(R u116 Z2589 116),(R Z4486 u100 100),(R (R (R Z5530 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨Z291,(R (R Z5702 u53 53) u100 100),Z291,Z291⟩,(R u92 Z1638 92),Z3254,Z4856⟩,⟨⟨Z497,(R (R u61 (R Z6219 u44 44) 61) u108 108),Z497,Z497⟩,(R (R Z1945 u46 46) u54 54),Z3570,Z5036⟩,⟨⟨(R u7 Z725 7),Z7295,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z2210 u41 41) u44 44) u59 59),(R Z4002 u100 100),(R Z5372 u63 63)⟩,⟨(R (R Z1126 u88 88) u118 118),(R u116 (R Z2713 u100 100) 116),Z4663,(R (R (R Z5550 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5741,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1715,(R u126 Z3306 126),(R Z4898 u53 53)⟩,⟨⟨Z573,Z6926,Z573,Z573⟩,(R u7 Z1993 7),Z3677,(R (R (R Z5227 u29 29) u45 45) u93 93)⟩,⟨⟨Z774,(R (R Z7483 u44 44) u108 108),Z774,Z774⟩,Z2441,Z4271,(R Z5416 u63 63)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2855,(R Z4743 u45 45),(R (R (R Z5568 u29 29) u53 53) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5594 u53 53) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 (R u84 Z1438 84) 92),(R (R Z2928 u88 88) u118 118),(R (R Z4813 u29 29) u93 93)⟩,⟨⟨(R u65 Z430 65),(R Z5805 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1771,Z3382,(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z7114 u44 44) u108 108),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z2058,Z3823,(R Z5276 u63 63)⟩,⟨⟨Z810,(R (R Z7845 u44 44) u108 108),Z810,Z810⟩,(R Z2504 u110 110),(R (R (R Z4407 u29 29) u53 53) u93 93),(R (R Z5516 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5634 u53 53),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1598,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4834 u53 53)⟩,⟨⟨Z481,(R Z5858 u53 53),Z481,Z481⟩,Z1900,Z3501,Z5002⟩,⟨⟨(R Z703 u110 110),(R (R Z7234 u44 44) u108 108),(R Z703 u110 110),(R Z703 u110 110)⟩,(R u121 Z2128 121),Z3875,(R (R (R Z5332 u29 29) u45 45) u93 93)⟩,⟨(R Z1070 u93 93),(R (R (R Z2634 u49 49) u52 52) u59 59),Z4570,(R (R Z5535 u29 29) u93 93)⟩⟩,⟨⟨⟨Z295,(R Z5708 u107 107),Z295,Z295⟩,(R u1 Z1666 1),(R Z3259 u125 125),(R Z4864 u53 53)⟩,⟨⟨(R Z515 u3 3),(R u61 Z6635 61),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1951,Z3616,(R Z5050 u63 63)⟩,⟨⟨(R u71 Z740 71),Z7338,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2336,Z4038,Z5380⟩,⟨(R u71 Z1171 71),Z2764,Z4684,(R (R (R (R Z5555 u29 29) u53 53) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5751 u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1729,Z3321,Z4921⟩,⟨⟨(R (R Z594 u68 68) u108 108),(R (R Z6978 u44 44) u108 108),(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,(R u71 Z2007 71),Z3713,(R (R Z5233 u29 29) u93 93)⟩,⟨⟨(R Z782 u8 8),Z7777,(R Z782 u8 8),(R Z782 u8 8)⟩,(R Z2450 u107 107),Z4302,(R (R Z5428 u29 29) u93 93)⟩,⟨(R (R Z1339 u82 82) u122 122),Z2862,Z4749,(R (R Z5572 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5577 u29 29) u53 53) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1373 92),Z2872,Z4777⟩,⟨⟨(R u71 Z369 71),(R Z5763 u45 45),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1756,Z3337,(R Z4933 u53 53)⟩,⟨⟨(R Z646 u93 93),(R (R Z7027 u44 44) u108 108),(R Z646 u93 93),(R Z646 u93 93)⟩,(R u71 Z2018 71),Z3759,(R Z5248 u100 100)⟩,⟨⟨Z797,(R (R Z7793 u44 44) u108 108),Z797,Z797⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z4374 u29 29) u93 93) u100 100),(R Z5481 u45 45)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5610,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,(R u126 Z1541 126),(R u121 Z2962 121),(R (R (R Z4818 u29 29) u45 45) u93 93)⟩,⟨⟨Z450,(R Z5818 u45 45),Z450,Z450⟩,(R (R Z1816 u100 100) u107 107),Z3437,(R (R Z4972 u29 29) u93 93)⟩,⟨⟨Z681,(R (R Z7154 u44 44) u108 108),Z681,Z681⟩,Z2076,Z3831,(R Z5287 u45 45)⟩,⟨(R (R u18 (R (R Z885 u2 2) u17 17) 18) u20 20),(R u121 Z2544 121),(R (R (R Z4419 u29 29) u63 63) u93 93),(R (R (R Z5521 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R Z5651 u63 63),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,Z1604,(R u126 Z3203 126),(R Z4843 u100 100)⟩,⟨⟨Z486,(R (R Z5870 u53 53) u63 63),Z486,Z486⟩,Z1911,Z3545,Z5018⟩,⟨⟨(R u7 Z713 7),(R (R Z7274 u44 44) u108 108),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3947,(R (R Z5338 u29 29) u93 93)⟩,⟨Z1076,(R Z2665 u83 83),(R Z4627 u45 45),(R (R (R Z5541 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5723 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u65 Z1695 65),(R u126 Z3292 126),Z4883⟩,⟨⟨(R Z544 u107 107),Z6886,(R Z544 u107 107),(R Z544 u107 107)⟩,(R (R Z1974 u110 110) u118 118),Z3656,(R Z5200 u45 45)⟩,⟨⟨(R u71 Z749 71),(R (R Z7379 u44 44) u108 108),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2401,(R Z4218 u107 107),(R (R Z5396 u45 45) u63 63)⟩,⟨(R u24 (R (R (R Z1207 u8 8) u20 20) u23 23) 24),(R Z2771 u125 125),(R Z4716 u53 53),(R (R (R Z5560 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5581 u29 29) u53 53) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 (R u84 Z1425 84) 92),Z2876,(R (R Z4785 u29 29) u93 93)⟩,⟨⟨(R u65 Z415 65),Z5777,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1760 u100 100),Z3353,(R Z4940 u100 100)⟩,⟨⟨(R Z651 u93 93),(R (R Z7049 u44 44) u108 108),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u71 Z2023 71),Z3776,(R Z5267 u63 63)⟩,⟨⟨Z802,(R (R Z7814 u44 44) u108 108),Z802,Z802⟩,Z2488,(R (R Z4384 u29 29) u93 93),(R (R (R Z5509 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8) u20 20),(R Z5623 u107 107),(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8) u20 20),(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u8 8) u20 20)⟩,(R u126 Z1546 126),(R u121 Z3046 121),(R (R (R Z4822 u29 29) u53 53) u93 93)⟩,⟨⟨Z459,(R (R Z5827 u45 45) u63 63),Z459,Z459⟩,(R u4 Z1831 4),Z3471,(R (R Z4977 u29 29) u93 93)⟩,⟨⟨Z689,(R (R Z7167 u44 44) u108 108),Z689,Z689⟩,Z2080,Z3860,Z5296⟩,⟨(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u23 23),Z2556,Z4448,(R (R (R Z5526 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨Z288,(R (R Z5678 u100 100) u107 107),Z288,Z288⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3244,Z4849⟩,⟨⟨Z490,(R u61 Z6143 61),Z490,Z490⟩,Z1921,Z3566,(R (R Z5028 u63 63) u107 107)⟩,⟨⟨(R u7 Z720 7),(R (R Z7283 u44 44) u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2187 u110 110) u122 122),(R (R Z3994 u29 29) u93 93),Z5347⟩,⟨Z1110,(R u116 (R u84 Z2705 84) 116),Z4650,(R (R (R Z5547 u29 29) u53 53) u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5736,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u65 Z1703 65),(R u126 Z3303 126),Z4891⟩,⟨⟨(R u4 Z551 4),Z6905,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u7 Z1987 7),Z3670,(R (R (R Z5223 u29 29) u93 93) u100 100)⟩,⟨⟨Z764,(R (R Z7464 u44 44) u108 108),Z764,Z764⟩,Z2431,(R (R Z4259 u29 29) u93 93),Z5405⟩,⟨(R u121 Z1277 121),Z2852,(R (R Z4737 u29 29) u93 93),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5585 u29 29) u63 63) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u92 (R u84 Z1434 84) 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4795 u53 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z5790 u45 45) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1764 u100 100),Z3373,Z4950⟩,⟨⟨Z657,(R (R Z7078 u44 44) u108 108),Z657,Z657⟩,Z2042,Z3783,Z5272⟩,⟨⟨Z807,(R (R Z7829 u44 44) u108 108),Z807,Z807⟩,(R (R Z2501 u108 108) u110 110),(R (R Z4396 u29 29) u93 93),(R (R (R Z5513 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5627 u45 45),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1588,(R Z3069 u107 107),Z4828⟩,⟨⟨Z476,Z5840,Z476,Z476⟩,(R (R Z1896 u45 45) u53 53),Z3495,(R Z4987 u53 53)⟩,⟨⟨(R Z700 u110 110),(R (R Z7184 u44 44) u108 108),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u121 Z2117 121),Z3864,(R (R (R Z5328 u29 29) u93 93) u100 100)⟩,⟨Z1053,(R (R (R Z2611 u82 82) u118 118) u122 122),Z4531,(R (R (R (R Z5531 u29 29) u63 63) u93 93) u100 100)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5704 u53 53) u63 63) u100 100),Z292,Z292⟩,(R u92 Z1639 92),Z3256,Z4857⟩,⟨⟨Z499,(R u61 Z6331 61),Z499,Z499⟩,(R (R Z1948 u46 46) u54 54),Z3579,(R Z5038 u53 53)⟩,⟨⟨(R u71 Z733 71),(R (R Z7303 u44 44) u108 108),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z2213 u41 41) u44 44) u59 59),(R Z4014 u107 107),(R Z5374 u45 45)⟩,⟨(R (R Z1127 u82 82) u118 118),Z2757,Z4666,(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5745,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1723,Z3315,(R (R Z4900 u53 53) u63 63)⟩,⟨⟨(R u92 Z575 92),(R (R Z6928 u44 44) u108 108),(R u92 Z575 92),(R u92 Z575 92)⟩,(R u7 Z1995 7),Z3708,(R (R Z5228 u29 29) u93 93)⟩,⟨⟨Z777,(R (R Z7485 u44 44) u108 108),Z777,Z777⟩,Z2443,(R Z4278 u107 107),(R (R Z5424 u29 29) u93 93)⟩,⟨(R u92 Z1315 92),Z2856,Z4745,(R (R Z5569 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5597 u63 63) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u92 Z1439 92),(R u121 Z2955 121),(R (R (R Z4814 u29 29) u93 93) u100 100)⟩,⟨⟨(R u65 Z431 65),(R (R Z5811 u53 53) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1773,Z3385,(R (R (R Z4967 u29 29) u93 93) u100 100)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7141 u44 44) u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2059,Z3824,(R (R Z5277 u45 45) u107 107)⟩,⟨(R u65 Z854 65),(R (R Z2506 u108 108) u110 110),(R (R (R Z4408 u29 29) u53 53) u93 93),(R (R (R Z5517 u29 29) u53 53) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5639 u53 53),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1600 u93 93),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z4836⟩,⟨⟨Z482,Z5860,Z482,Z482⟩,Z1902,Z3505,(R Z5011 u63 63)⟩,⟨⟨(R Z704 u110 110),(R (R Z7261 u44 44) u108 108),(R Z704 u110 110),(R Z704 u110 110)⟩,(R Z2131 u107 107),Z3881,(R (R Z5333 u29 29) u93 93)⟩,⟨Z1072,(R u116 Z2640 116),Z4579,(R (R Z5536 u29 29) u93 93)⟩⟩,⟨⟨⟨Z296,(R Z5709 u45 45),Z296,Z296⟩,(R u1 Z1672 1),(R Z3260 u125 125),Z4865⟩,⟨⟨Z520,(R (R u61 (R Z6639 u44 44) 61) u108 108),Z520,Z520⟩,Z1954,Z3618,(R (R Z5053 u53 53) u63 63)⟩,⟨⟨(R u71 Z742 71),Z7340,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z2342 u110 110) u125 125),Z4042,(R Z5381 u63 63)⟩,⟨(R u71 Z1175 71),(R (R Z2766 u118 118) u125 125),(R Z4691 u63 63),(R (R (R Z5556 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5753 u45 45) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1743,Z3325,(R (R Z4923 u29 29) u93 93)⟩,⟨⟨Z599,(R (R Z7005 u44 44) u108 108),Z599,Z599⟩,(R u71 Z2010 71),Z3715,(R (R (R Z5234 u29 29) u63 63) u93 93)⟩,⟨⟨(R Z783 u8 8),(R (R Z7778 u44 44) u108 108),(R Z783 u8 8),(R Z783 u8 8)⟩,(R Z2452 u107 107),(R Z4322 u100 100),(R Z5435 u45 45)⟩,⟨Z1341,Z2863,(R Z4750 u63 63),(R (R (R Z5573 u29 29) u53 53) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18688 ok18688)
