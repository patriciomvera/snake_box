import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 7674728314962298044424) (lf 57349)) (node (lf 2617548835) (lf 900803493458673688) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9150666023434607001652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 9150621013826612281444) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 13490069641) (lf 1116976279532273688) (lf 720658409657204758) (lf 13490069641)) (node (lf 8633913991695816810634) (lf 981883680853491740) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 981886979388637242) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 1130525561656688652) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 864793392365174842) (lf 104464745562150) (lf 1543675923)) (node (lf 16174817457) (lf 136347495596060) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882121) (lf 109959619117128) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018049) (lf 1103492970386636836) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268893333) (lf 1053968763756265483) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 9150620983040286703660) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668560) (lf 981902372551442516) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 16442392646) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335429) (lf 3162479) (lf 5903624713299868942348) (lf 1335429)) (node (lf 55528894275589) (lf 981868287690965016) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874309) (lf 900819986669961270) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175177901) (lf 1117024657439916144) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 119856096296988) (lf 882787996242837526) (lf 774698310208405636)) (node (lf 103915728511117) (lf 1116992771199516700) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 1035930177333149754) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 1130534358286712852) (lf 1859763) (lf 1859763))) (node (node (lf 15944596496403) (lf 1080973870792310856) (lf 107764891058244) (lf 15944596496403)) (node (lf 12550824099) (lf 1080989262411497500) (lf 12550824099) (lf 12550824099)) (node (lf 6376087635) (lf 8486529204579442917448) (lf 6376087635) (lf 6376087635)) (node (lf 3416479) (lf 1130525563401519142) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 963853888912588824) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372719) (lf 8412580087702768582708) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 123153758814292) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 138002668781648) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 693631314334793740) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8486484142194890063896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1116992771199762486) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 134699301781512) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187975) (lf 981879282806915079) (lf 882809990904578074) (lf 1187975)) (node (lf 11879702695) (lf 1008911876090232860) (lf 11879702695) (lf 11879702695)) (node (lf 5704933445) (lf 981890277923520576) (lf 5704933445) (lf 5704933445)) (node (lf 16712130791) (lf 1130534358420930582) (lf 16712130791) (lf 16712130791))) (node (node (lf 810731505810817156) (lf 117656804573268) (lf 114355115524166) (lf 810731505810817156)) (node (lf 1396146124410372118) (lf 9150404810258172526636) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 745549) (lf 125351037141068) (lf 745549) (lf 745549)) (node (lf 3244303) (lf 138001461411888) (lf 3244303) (lf 3244303))) (node (node (lf 1946329101) (lf 6715425574329711493144) (lf 1946329101) (lf 1946329101)) (node (lf 12953559217) (lf 1035926877187440692) (lf 12953559217) (lf 12953559217)) (node (lf 1099008066820014244) (lf 8486484176279750525014) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3473729) (lf 7231790284410349322248) (lf 3473729) (lf 3473729)))) (node (node (node (lf 73735) (lf 774702707851493400) (lf 720657310145576980) (lf 73735)) (node (lf 11879620745) (lf 9150666008041444212760) (lf 11879620745) (lf 11879620745)) (node (lf 5436448837) (lf 1035927978309894198) (lf 5436448837) (lf 5436448837)) (node (lf 62129454063665) (lf 1130488178260787212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 1026919677798285319) (lf 999887084515426336) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 117653516156956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511405016791359471638) (lf 8634112159970596012096) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 138001461280800) (lf 2056379) (lf 2056379))) (node (node (lf 7896026202252887867526) (lf 1080981565829988359) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499289) (lf 1008900880974118956) (lf 1499289) (lf 1499289)) (node (lf 123710025195727) (lf 1035951066443415628) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 138002266832970) (lf 3277083) (lf 3277083))) (node (node (lf 35736342700049) (lf 8412535036313332006936) (lf 35736342700049) (lf 35736342700049)) (node (lf 46734412161093) (lf 9150548929844295155764) (lf 46734412161093) (lf 46734412161093)) (node (lf 135255904018598) (lf 8634112174264247173210) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178833) (lf 720650711867850760) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548869) (lf 3391845) (lf 74772696842248) (lf 548869)) (node (lf 11208532131) (lf 8412616101106624823320) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 8412553067204515938358) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 1053967665586847844) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 221195) (lf 98965106622492) (lf 855775198732140566) (lf 221195)) (node (lf 26941055131685) (lf 1080962874132037660) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 1116994970223018042) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1103472078591655956) (lf 2023669) (lf 2023669))) (node (node (lf 5570224147) (lf 105562176651328) (lf 91266445148198) (lf 5570224147)) (node (lf 3691421747) (lf 1080981565829988380) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 1026930672914825288) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 137999715991588) (lf 3162371) (lf 3162371))) (node (node (lf 88520954912905) (lf 1080992560946429959) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 1080958477025542188) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589553824) (lf 1080981565829988436) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391789) (lf 134706147213382) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597575) (lf 3342703) (lf 6493920523659648335884) (lf 1597575)) (node (lf 15369281699) (lf 1053925882802634776) (lf 15369281699) (lf 15369281699)) (node (lf 57730333810761) (lf 1026920777310109750) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574827) (lf 1130485978969063432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 94567463469188) (lf 126453166161948) (lf 1071939182068809750) (lf 94567463469188)) (node (lf 8707655931444491223180) (lf 102260219002908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1080966173606936634) (lf 5839167571) (lf 5839167571)) (node (lf 2007269) (lf 1130494776001740822) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 5637767179) (lf 130854635290694) (lf 46732801122323)) (node (lf 29140480991253) (lf 1117019159478976540) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107521051) (lf 1026930674659786824) (lf 6107521051) (lf 6107521051)) (node (lf 3383707) (lf 1130534359494672422) (lf 3383707) (lf 3383707))) (node (node (lf 102264984453258) (lf 1035911484024258584) (lf 102264984453258) (lf 102264984453258)) (node (lf 105565935583406) (lf 900818886621462580) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731139018789) (lf 1117018059967332436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 138004682096728) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 747674509863337996) (lf 4630814725)) (node (lf 15503515811) (lf 8855446045267516456984) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 9150566945342316298294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411994831) (lf 1103496267042521096) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 1035922481624170540) (lf 84669375381530) (lf 1695883)) (node (lf 12819226795) (lf 1116998268757737500) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 1080969471202066496) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 1130496975293464602) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 125351037140999) (lf 130849266401350) (lf 30238650343447)) (node (lf 1396180759362191382) (lf 864785691555921964) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 794653) (lf 136347495596108) (lf 794653) (lf 794653)) (node (lf 3178773) (lf 1130514568956166192) (lf 3178773) (lf 3178773))) (node (node (lf 2080595991) (lf 810731501447970840) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 98964502839348) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 8855464093750886432854) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 5903633718300100444168) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122439) (lf 900803497418096664) (lf 882809990501924884) (lf 1122439)) (node (lf 1400875) (lf 94563100622876) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 864793388674187322) (lf 5436465227) (lf 5436465227)) (node (lf 132507192107217) (lf 1130493675819008012) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731940489) (lf 837769595577647158) (lf 747687705076613156) (lf 9731940489)) (node (lf 11879702701) (lf 126450682920988) (lf 11879702701) (lf 11879702701)) (node (lf 122060220809366) (lf 9150639008433912496192) (lf 122060220809366) (lf 122060220809366)) (node (lf 2105589) (lf 1130525562998865952) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768341) (lf 1008926172627337306) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482905) (lf 8412679162496524402732) (lf 1482905) (lf 1482905)) (node (lf 123160269340878) (lf 1035953265466703948) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244321) (lf 138003609010270) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919820304) (lf 9150404799263056248856) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 8412724202890844700724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 1080983765792981082) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277139) (lf 738665111585325064) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 936823495189987336) (lf 548875)) (node (lf 11476983971) (lf 900803496814116888) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 864791189650931766) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234498250) (lf 8855491124144743727206) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1269899) (lf 9060319260) (lf 747680008495218710) (lf 1269899)) (node (lf 1351106279510458404) (lf 864791188308672540) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901350691461298454544) (lf 8265123232001670463546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 1103489670777962516) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 109960223096904) (lf 104465416650800) (lf 14161191059)) (node (lf 3691405347) (lf 119855223881756) (lf 3691405347) (lf 3691405347)) (node (lf 66526426865689) (lf 1117002666804412488) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 1130500274633703462) (lf 3227907) (lf 3227907))) (node (node (lf 720660063086346376) (lf 774702701744455704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9224227823600260169882) (lf 819754093328646196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7181492323) (lf 1026940568519524436) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 138002265997386) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7453151215494289850380) (lf 1597587)) (node (lf 12148056197) (lf 8043744270026546003992) (lf 12148056197) (lf 12148056197)) (node (lf 99135754527527676485877768) (lf 100064014467126) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 69826438324327) (lf 1103472077786349576) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 136348502523932) (lf 1071939182068957206) (lf 385041)) (node (lf 1433647) (lf 1035930175722176540) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 900825487046672448) (lf 6107586627) (lf 6107586627)) (node (lf 8121147479) (lf 138001461198870) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 123154362794060) (lf 130854635290712) (lf 46732801155093)) (node (lf 169328347742228) (lf 131949851967516) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410684874907) (lf 9150639012831959007304) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 138000118366250) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 6641602569237720039448) (lf 18143888236565) (lf 18143888236565)) (node (lf 21475369008) (lf 8412616116499787612212) (lf 21475369008) (lf 21475369008)) (node (lf 1603336999258325028) (lf 1117019159478976596) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391803) (lf 138004682096744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 104463000600588) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8855464059666025971736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 8486529194683838267446) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8855513644349823500462) (lf 1103503963624030216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927837190414745734) (lf 94567329153068) (lf 747685506053357600) (lf 927837190414745734)) (node (lf 16040583343) (lf 963880277192015900) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 9150548936441364922432) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440295513) (lf 1130517866014703642) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 84023517438318590189256710) (lf 126450682986507) (lf 122052770775128) (lf 84023517438318590189256710)) (node (lf 12282290327) (lf 9150449846254446313516) (lf 12282290327) (lf 12282290327)) (node (lf 12839366270349736509468) (lf 1035945568885194828) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3211543) (lf 1130525564072607792) (lf 3211543) (lf 3211543))) (node (node (lf 18144022470681) (lf 8486313005409049673752) (lf 18144022470681) (lf 18144022470681)) (node (lf 5033746499) (lf 1026919677798547508) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 9150621006130030886998) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 7231799291609604079624) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852274697) (lf 83568521052171) (lf 882786896731209748) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 1116987273641295900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150449853951027707962) (lf 5302214727) (lf 5302214727)) (node (lf 141303419117745) (lf 1103478675124649996) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715081) (lf 100064886947894) (lf 999903581887512612) (lf 10805715081)) (node (lf 132504104607919) (lf 8456339484) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951382) (lf 109956800544840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007229) (lf 1130494776941264932) (lf 2007229) (lf 2007229))) (node (node (lf 48930482233367) (lf 1026943867054456839) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711688345) (lf 8412697176895033917484) (lf 16711688345) (lf 16711688345)) (node (lf 53332690018385) (lf 1080990361923141708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 138004682752110) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454617) (lf 837753102030815256) (lf 123708011454617) (lf 123708011454617)) (node (lf 109964384813188) (lf 8855464075059188760628) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642341) (lf 8855464099248444571744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408215) (lf 792708307113869320) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 1071931485487562760) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 1035911484024651800) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745223) (lf 8633941017687197483062) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177963) (lf 1080990362862747750) (lf 16175177963) (lf 16175177963))) (node (node (lf 42334217805837) (lf 9060384796) (lf 104463671689238) (lf 42334217805837)) (node (lf 97318390292621) (lf 1026920777309929500) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 1026922978078392378) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 134700107235348) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1008916276754251848) (lf 96764003287088) (lf 12013756563)) (node (lf 12148170915) (lf 1117015860944044060) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 9150548940839411433544) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293443) (lf 1130514568285077542) (lf 3293443) (lf 3293443))) (node (node (lf 32437539397651) (lf 864774695634042904) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559213) (lf 8486322028001467220020) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1026943867054456916) (lf 15369789635) (lf 15369789635)) (node (lf 3326257) (lf 1103512764146368586) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3539315) (lf 666609717644263436) (lf 872488965)) (node (lf 1368103) (lf 8634040080386325397528) (lf 1368103) (lf 1368103)) (node (lf 114362699776136) (lf 1026920777310175286) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438291503) (lf 1130500272620437512) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647199) (lf 94563100622859) (lf 720660608680460314) (lf 647199)) (node (lf 3154468903) (lf 105558217064476) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1026926274868248640) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 134700241453078) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980732527781374738436) (lf 126450682920971) (lf 107759119417412) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 7084369473998944649260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126020317460381850) (lf 1117002667207360584) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 134701583761450) (lf 3195149) (lf 3195149))) (node (node (lf 1946378261) (lf 8264916047727113371672) (lf 1946378261) (lf 1946378261)) (node (lf 12953575613) (lf 900818889976905780) (lf 12953575613) (lf 12953575613)) (node (lf 1099008066820260036) (lf 128651317035092) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3350935) (lf 630578719320277000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 675621313871790100) (lf 11074183301)) (node (lf 1450151) (lf 8855473066865280729112) (lf 1450151) (lf 1450151)) (node (lf 8634058124478159274122) (lf 1026920779055136822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1130534357481406472) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 98965106884660) (lf 882793493800976416) (lf 3288473613)) (node (lf 62126769446957) (lf 1080973869248479260) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470487) (lf 1008911878103760960) (lf 52232641470487) (lf 52232641470487)) (node (lf 206716307046488) (lf 1103472079396962336) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 118209782161559) (lf 9060728916) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322647) (lf 94563637755948) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364418639) (lf 1026940568519524428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 1130534360165761072) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 6863008534118911098904) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1116991671688134708) (lf 14161633475) (lf 14161633475)) (node (lf 135255904018658) (lf 1080981566769725526) (lf 135255904018658) (lf 135255904018658)) (node (lf 3195211) (lf 675614717875765256) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205143286557491204) (lf 1026904284635267079) (lf 81370840498196) (lf 9740205143286557491204)) (node (lf 129205167055019) (lf 900818886352863260) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731143) (lf 1035930175722324026) (lf 7449731143) (lf 7449731143)) (node (lf 9445818464107209818288) (lf 137998105100300) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 1026920777309929483) (lf 90166933520420) (lf 14027071633)) (node (lf 106114751766673) (lf 125351037141020) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603545) (lf 1026930672914759752) (lf 48934106603545) (lf 48934106603545)) (node (lf 210015244697710) (lf 1130500274499485732) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 48929945329673) (lf 1080989263955099748) (lf 48929945329673) (lf 48929945329673)) (node (lf 32439015923739) (lf 9150611975841031946284) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 128651317035084) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 134703730999366) (lf 3309863) (lf 3309863))) (node (node (lf 123158188531864) (lf 8412580072309605793816) (lf 123158188531864) (lf 123158188531864)) (node (lf 125357748953220) (lf 9150620987438333214772) (lf 125357748953220) (lf 125357748953220)) (node (lf 13282160193960349040712) (lf 1035951068054077536) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178845) (lf 104462732165128) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 90117) (lf 3342687) (lf 882780299661443080) (lf 90117)) (node (lf 2885984291) (lf 900803493995544600) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 1080962875072053300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545429098570) (lf 1035953267077333092) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 13490135177) (lf 83571944439832) (lf 8191075027137100775446) (lf 13490135177)) (node (lf 8633913990596238000266) (lf 1008905279020367900) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 1026922976333430842) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 134699570495500) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1071961176059789350) (lf 1812111379)) (node (lf 16174686353) (lf 8456405020) (lf 16174686353) (lf 16174686353)) (node (lf 48934106505241) (lf 963880277192114248) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952545) (lf 1130514568150859812) (lf 17248952545) (lf 17248952545))) (node (node (lf 88520954929289) (lf 1080990363466727526) (lf 88520954929289) (lf 88520954929289)) (node (lf 103916399648923) (lf 1035922480751755308) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709957996704) (lf 1008923970718318676) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260715) (lf 138003608223814) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597573) (lf 3244399) (lf 6051198665889813790732) (lf 1597573)) (node (lf 10773132750418740527108) (lf 1008889885857841176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745221) (lf 900819989488533558) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 1103458883646619656) (lf 15906676909) (lf 15906676909))) (node (node (lf 79174300680324) (lf 125351036682247) (lf 82469278236694) (lf 79174300680324)) (node (lf 103915460010125) (lf 100064014286876) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080978823360086160) (lf 8855491099955487916090) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1728691) (lf 1130488178931875862) (lf 1728691) (lf 1728691))) (node (node (lf 29138736029715) (lf 1117002667811340360) (lf 12751405126) (lf 29138736029715)) (node (lf 12550824083) (lf 1117018059967332380) (lf 12550824083) (lf 12550824083)) (node (lf 6376087579) (lf 8634103157169387765832) (lf 6376087579) (lf 6376087579)) (node (lf 3449251) (lf 134701315325990) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 981868287690506264) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309487) (lf 8486367063997741006900) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772442819) (lf 1035953265466703956) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 1130534362313244752) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 855771899526119436) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 8634058094784834912280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50032947060803) (lf 100064014532662) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090799) (lf 137997836664840) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433745) (lf 981879286095626284) (lf 104463940124698) (lf 1433745)) (node (lf 12819243183) (lf 1026926274868150300) (lf 12819243183) (lf 12819243183)) (node (lf 5704933397) (lf 1008911876090396736) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 1103469879971020826) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966046916740) (lf 117657073008724) (lf 114356189265990) (lf 98966046916740)) (node (lf 1396180759362289702) (lf 837764093791649836) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 745501) (lf 126450682986572) (lf 745501) (lf 745501)) (node (lf 3260687) (lf 134701986136112) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 6862999526919656341528) (lf 2214846491) (lf 2214846491)) (node (lf 12953559201) (lf 1053941275965358132) (lf 12953559201) (lf 12953559201)) (node (lf 1892455) (lf 9150566962934502342742) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 666607516339306504) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 810731504870522904) (lf 738671708655091732) (lf 188423)) (node (lf 1351817) (lf 810742494416699420) (lf 1351817) (lf 1351817)) (node (lf 5167947789) (lf 9150639002936354357302) (lf 5167947789) (lf 5167947789)) (node (lf 1657386792662138960) (lf 1103469879031496716) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 3288604689) (lf 1026919677798285323) (lf 87967910264864) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 119852807847964) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976631447) (lf 8855473088855513284672) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105595) (lf 1103489671583268896) (lf 2105595) (lf 2105595))) (node (node (lf 963870386017198214) (lf 1080981567373705302) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2039991) (lf 1035922479140995116) (lf 2039991) (lf 2039991)) (node (lf 123710025162959) (lf 1080987063388209228) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326235) (lf 138002669486160) (lf 3326235) (lf 3326235))) (node (node (lf 53330676293657) (lf 8486322012608304431128) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 963869284760207412) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 8855473103149164445786) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 720650713075810312) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286727) (lf 3424613) (lf 999873890375745544) (lf 286727)) (node (lf 11476967587) (lf 8486403077401597247512) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 8486340043499488362550) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 9150666049822886068324) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 352267) (lf 98965375057948) (lf 747680006213517334) (lf 352267)) (node (lf 26941055131661) (lf 1116991671687872540) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 102263037788218) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056437) (lf 1103473178103300116) (lf 2056437) (lf 2056437))) (node (node (lf 5570256915) (lf 963875882433953856) (lf 104465013866538) (lf 5570256915)) (node (lf 3959857203) (lf 1117010363385823260) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 1035937872303784008) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 1103512761596231716) (lf 3187075) (lf 3187075))) (node (node (lf 10805780629) (lf 1117024658043895920) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150620029098) (lf 1116987274044571692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1117010363385823316) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 138004682096710) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3375473) (lf 855765302456254476) (lf 1204363)) (node (lf 125905692565667) (lf 1080947480969510936) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 1035927976699068470) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574823) (lf 1130488177992351752) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 139275) (lf 128649974218763) (lf 909809594007109654) (lf 139275)) (node (lf 8707709976289488486540) (lf 981886979388424220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 1116994970625966138) (lf 5704933443) (lf 5704933443)) (node (lf 2007221) (lf 1130496975025029142) (lf 2007221) (lf 2007221))) (node (node (lf 29139004497941) (lf 9328820300) (lf 111063425810506) (lf 29139004497941)) (node (lf 169328347856932) (lf 126452293746716) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909905947) (lf 8855473093253559795784) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178761) (lf 1103478677137915946) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 1080947480969052184) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 900818887158333492) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727339076) (lf 125352782102612) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473719) (lf 134705073422430) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 855777397084340236) (lf 9463472261)) (node (lf 12282355879) (lf 9150593950447406153752) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 981884782781349942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 1130517864806744072) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433735) (lf 1053936880133685292) (lf 1071941381092212762) (lf 1433735)) (node (lf 16040452267) (lf 105561572507676) (lf 16040452267) (lf 16040452267)) (node (lf 5704818709) (lf 1116998268757901376) (lf 5704818709) (lf 5704818709)) (node (lf 16577650871) (lf 1130500273828397082) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 125353386082388) (lf 122052770775110) (lf 47832447000599)) (node (lf 12282388631) (lf 864785692092792876) (lf 12282388631) (lf 12282388631)) (node (lf 696397) (lf 8456405068) (lf 696397) (lf 696397)) (node (lf 3195157) (lf 1130517867491098672) (lf 3195157) (lf 3195157))) (node (node (lf 6375596059) (lf 7896017195049270280216) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 963869282075836468) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 9150611998930776129622) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 6124994647185017716744) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 83571944030232) (lf 104463537471508) (lf 1237127)) (node (lf 58826892337187) (lf 94563637493788) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465223) (lf 8412580091001303466042) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363537) (lf 1130494775330652172) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10805715085) (lf 900819990092513334) (lf 792723700276658212) (lf 10805715085)) (node (lf 132503030849709) (lf 128649974611996) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 1053947874377547840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105581) (lf 134700912672800) (lf 2105581) (lf 2105581))) (node (node (lf 13745439023113) (lf 1035947770123173978) (lf 13745439023113) (lf 13745439023113)) (node (lf 2039989) (lf 8486466138791496826924) (lf 2039989) (lf 2039989)) (node (lf 122610177982670) (lf 1080989262411497548) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277089) (lf 16443228264) (lf 3277089) (lf 3277089))) (node (node (lf 87046201075363972919787536) (lf 819738703521300504) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571876035) (lf 8486511179185817124916) (lf 125907571876035) (lf 125907571876035)) (node (lf 66528037642343) (lf 1117012562812010586) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342675) (lf 747672310840082440) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 286739) (lf 3309929) (lf 936823496263729160) (lf 286739)) (node (lf 12013887651) (lf 83568521478168) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 8265006136212335362102) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234498218) (lf 9150639029324633423974) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1400971) (lf 5100503051) (lf 792716003695263766) (lf 1400971)) (node (lf 1351104630041640972) (lf 100060658843676) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573321) (lf 8486484160886587736122) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056439) (lf 134700107087892) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 109960223162440) (lf 96762929397808) (lf 10403111059)) (node (lf 3691405331) (lf 1026943867054456860) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 109959619182664) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 138001461329958) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 810731499300290584) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 819754093865517108) (lf 12953559227) (lf 12953559227)) (node (lf 6913024067) (lf 1035947767908483156) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 1130525565817438282) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3359091) (lf 7674512144379207122956) (lf 1597603)) (node (lf 15369412773) (lf 8265105198911463276568) (lf 15369412773) (lf 15369412773)) (node (lf 99135754527527676485861384) (lf 963870381587464246) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826438324303) (lf 1130494775062216712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647185) (lf 136348770959388) (lf 999881587628425238) (lf 647185)) (node (lf 3288719403) (lf 1053944574500093980) (lf 3288719403) (lf 3288719403)) (node (lf 102157552558725185994768402) (lf 105558754033728) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 1103489670912180246) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 125353386082380) (lf 130854635290728) (lf 29139004465157)) (node (lf 12685058213) (lf 136347898544156) (lf 12685058213) (lf 12685058213)) (node (lf 1126021967331868874) (lf 1053952272424058952) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293449) (lf 1130514568553513002) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 774702703892070424) (lf 18143888236557) (lf 18143888236557)) (node (lf 21475368992) (lf 8486403092794760036404) (lf 21475368992) (lf 21475368992)) (node (lf 1603338648727093284) (lf 126452293746772) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440955) (lf 5460866824533992112136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 104463000731660) (lf 10000375941)) (node (lf 11879637157) (lf 9150611964845915668504) (lf 11879637157) (lf 11879637157)) (node (lf 981897982089117834) (lf 8634103147273783115830) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080995317913600174) (lf 1130525561388253192) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187857) (lf 837768496066019380) (lf 765699903489130528) (lf 1187857)) (node (lf 1450033) (lf 981894675969933340) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 8412697187890150195264) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264484952) (lf 134700510019610) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 84023517546408279781031942) (lf 131950455947348) (lf 130849266532440) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 900814489111822380) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 1117010363385823308) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 134701986414640) (lf 3227927) (lf 3227927))) (node (node (lf 35736342749213) (lf 8855247886883911794712) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 1035926877187506228) (lf 13624713411) (lf 13624713411)) (node (lf 108203214755541699262988326) (lf 1035945570495938646) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293511) (lf 675614715594063880) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9739988966106397196292) (lf 83572212531224) (lf 81369766608916) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 94566456066076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 864793391492759610) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837136) (lf 1130500272888872972) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879456905) (lf 963870384875814966) (lf 104464611344420) (lf 11879456905)) (node (lf 12953460909) (lf 117653516222492) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 963880277192048712) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941693) (lf 1103475378200330276) (lf 1941693) (lf 1941693))) (node (node (lf 48929945346057) (lf 1026943867054456843) (lf 48929945346057) (lf 48929945346057)) (node (lf 2039961) (lf 8486484153190006341676) (lf 2039961) (lf 2039961)) (node (lf 53332690018337) (lf 1117019159478976588) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 134703328313412) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454609) (lf 7379562404179991855128) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 9150611980239078457396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 9150612004428334268512) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424599) (lf 792708308187611144) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 999873891047030792) (lf 1106053)) (node (lf 55528894275619) (lf 1080947480969445400) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 8855301946572114755638) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726117) (lf 1117019159881777254) (lf 15906726117) (lf 15906726117))) (node (node (lf 80999653353768227677749252) (lf 5637373963) (lf 999903580947988502) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1035927976698888220) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085524113) (lf 8634112156672061128762) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 134700107366420) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1026930675263766600) (lf 1071953475720118320) (lf 14161240211)) (node (lf 12148170899) (lf 123153758814236) (lf 12148170899) (lf 12148170899)) (node (lf 103971162662587912732344344) (lf 8486484168583169130568) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3318163) (lf 1130517866820010022) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 900803493189877784) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685058221) (lf 9150404814656219037748) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 1035951066443415636) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 1130534361910591562) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 8781316788803793485836) (lf 1409359877)) (node (lf 56628540137507) (lf 8855401009271242670104) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490487432) (lf 1035927976699134006) (lf 13490487432) (lf 13490487432)) (node (lf 110620845065368920025317422) (lf 134702926200840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 94567060373548) (lf 738675007189975066) (lf 647215)) (node (lf 7449468971) (lf 105558753935388) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 1035933474257207360) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 1130525562327777302) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 128649974611979) (lf 936856480538820676) (lf 810731505810817156)) (node (lf 1499191) (lf 819749695819005996) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 117653516222540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 138000118644778) (lf 3244301) (lf 3244301))) (node (node (lf 1946378253) (lf 8412490000317058220056) (lf 1946378253) (lf 1946378253)) (node (lf 12953575601) (lf 98961684267060) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260004) (lf 1117024657037197396) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375425) (lf 630578720528236552) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 117656804573195) (lf 855768601528057876) (lf 13221666949)) (node (lf 11879637129) (lf 9150620972045170425880) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 8634112154473037873206) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 1103463281961631756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957261) (lf 98961684070411) (lf 87966836375584) (lf 5435957261)) (node (lf 62125695672337) (lf 1117002666804314140) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 8634103152771341254720) (lf 52232641372183) (lf 52232641372183)) (node (lf 140754200477940) (lf 1130494776672829472) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 118209782145171) (lf 981902375571374166) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499317) (lf 963864884029259820) (lf 1499317) (lf 1499317)) (node (lf 69825364418591) (lf 1117012562409111628) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424537) (lf 134703329296452) (lf 3424537) (lf 3424537))) (node (node (lf 53328528777241) (lf 819738700702728216) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 98964502904884) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 8486511200076538052698) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244363) (lf 5903651732698609958920) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205143287027277830) (lf 1026904286984699928) (lf 1071938082557329428) (lf 9740205143287027277830)) (node (lf 129205167022243) (lf 98961147199516) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449862223) (lf 1053944574500241466) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731607728) (lf 1103492968776024076) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 765703202024013862) (lf 14027202705)) (node (lf 132504104607917) (lf 126450682986524) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348809) (lf 1035937872303718472) (lf 53332287348809) (lf 53332287348809)) (node (lf 210015244697694) (lf 138001461313572) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 48930482233353) (lf 1080989262411497483) (lf 48930482233353) (lf 48930482233353)) (node (lf 172627285393450) (lf 1026915281496997932) (lf 172627285393450) (lf 172627285393450)) (node (lf 141302345490641) (lf 1117024657037197388) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326247) (lf 138002265882694) (lf 3326247) (lf 3326247))) (node (node (lf 123158188531856) (lf 8855301930079440338968) (lf 123158188531856) (lf 123158188531856)) (node (lf 47834058006599) (lf 1035926878798266420) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196226605860044872) (lf 9150666047623862812768) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3293533) (lf 999903580008464392) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 882780300735184904) (lf 155653)) (node (lf 6644080675) (lf 7896107267041817853976) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768226848774) (lf 837769591886659638) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 8855491123045232099428) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7379382255801213173892) (lf 94560953008139) (lf 855774099220496406) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 1026919677798285340) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 1035930175722389562) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 1130534357749841932) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 900825487650652224) (lf 91265371258918) (lf 5570207763)) (node (lf 132504104607889) (lf 1008923970718318620) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882073) (lf 981894675970031688) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952513) (lf 134701180977188) (lf 17248952513) (lf 17248952513))) (node (node (lf 10805780631) (lf 1080990361923141643) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 8855491092258906521644) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589668512) (lf 1026938369496236116) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309867) (lf 16442523718) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3285391) (lf 6124985642184786214924) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1026904284635758616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 100061195894838) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1130480481410842632) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 125351036682251) (lf 999881586957139990) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 864793387331960860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080987069898670224) (lf 9150639005135377612858) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056518695862450) (lf 1130491477466808342) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004465171) (lf 109960223506504) (lf 122058542137414) (lf 29139004465171)) (node (lf 6863008549520194945170) (lf 125352782102556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586635) (lf 8855464086054305038408) (lf 6107586635) (lf 6107586635)) (node (lf 3482023) (lf 137999850209318) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897410068490) (lf 1008889885857382424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299327662) (lf 8855301945472603127860) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15772442787) (lf 1053967664244621396) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 16442523736) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 720652912099065868) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 8412724187497681911832) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979623499) (lf 9150548930943806783542) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 1103492968507588616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 1026915279751708679) (lf 84668301492250) (lf 1695889)) (node (lf 16040468655) (lf 1035933474257109020) (lf 16040468655) (lf 16040468655)) (node (lf 5973385285) (lf 1026926274868314176) (lf 5973385285) (lf 5973385285)) (node (lf 16712130743) (lf 1130491477735243802) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966248267908) (lf 119856096297044) (lf 122052099637318) (lf 98966248267908)) (node (lf 1396180759362289686) (lf 8043618180232095678508) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 794709) (lf 128649974677580) (lf 794709) (lf 794709)) (node (lf 3293455) (lf 138000521019440) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 7084360455804573614104) (lf 2214846487) (lf 2214846487)) (node (lf 12953460897) (lf 1080962874132234292) (lf 12953460897) (lf 12953460897)) (node (lf 61029942616135) (lf 9150593984532266614870) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 666607517547266056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 810731505138958360) (lf 765693306419363860) (lf 319495)) (node (lf 1450121) (lf 819749693805658140) (lf 1450121) (lf 1450121)) (node (lf 12248998395249496195084) (lf 1080963974583681078) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1657386792662138928) (lf 1130491476795719692) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5436088337) (lf 1035926879402246196) (lf 1071944679627096096) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 123151745384476) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804653068439) (lf 9150620994035402981440) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056429) (lf 1130514567882424352) (lf 2056429) (lf 2056429))) (node (node (lf 963870385950048390) (lf 1117010364392734806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711606425) (lf 1116987273641623596) (lf 16711606425) (lf 16711606425)) (node (lf 123160269373654) (lf 1117015860944044108) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178785) (lf 16443228248) (lf 3178785) (lf 3178785))) (node (node (lf 87045020344130017658339344) (lf 8633895965198249279512) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 9150566944242804670516) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 1035947769519194202) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244369) (lf 8191075019440519381000) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 74773770584072) (lf 548871)) (node (lf 12013838499) (lf 8633977029991542095896) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 9150422830154240180278) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 1080989263351119972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 614411) (lf 102263909990428) (lf 747680007421476886) (lf 614411)) (node (lf 24741897609229) (lf 98964502642716) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 8043744288718243676218) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 1103475377126588436) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 981890281211904064) (lf 93464394514474) (lf 10134659219)) (node (lf 3557187603) (lf 1035947767908483100) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 1053952271081701448) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 1130534359360454692) (lf 3195139) (lf 3195139))) (node (node (lf 10268876937) (lf 131950456062064) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029082) (lf 6863008549512073887796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6913040483) (lf 117656200593492) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 1130517869235929162) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3441009) (lf 7231790286609372577804) (lf 1335435)) (node (lf 12148121765) (lf 1116976278525345816) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 1053942375476985910) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574799) (lf 1103469878763061256) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 139271) (lf 131948911755271) (lf 8191291199919214952470) (lf 139271)) (node (lf 8707709974640019669132) (lf 1008908577555300380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 900825484228100160) (lf 5839151171) (lf 5839151171)) (node (lf 8523817079) (lf 1103478675795738646) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190542357) (lf 117656804573260) (lf 122058542137432) (lf 46731190542357)) (node (lf 169328347856916) (lf 1117021358502264860) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 9150620998433449492552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 1130500274902138922) (lf 3211529) (lf 3211529))) (node (node (lf 119859250946186) (lf 1116976278524887064) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015844192430) (lf 7896107282434980642868) (lf 105015844192430) (lf 105015844192430)) (node (lf 1603338648727339044) (lf 1053968763756265556) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522871) (lf 1130534363252768862) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 765688908372852748) (lf 10000343173)) (node (lf 15503581351) (lf 1008889887871205400) (lf 15503581351) (lf 15503581351)) (node (lf 129207314800843) (lf 8412724203990356328502) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913796814) (lf 134699301928968) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695879) (lf 1080958476085460999) (lf 738678305724858400) (lf 1695879)) (node (lf 12819226791) (lf 109956263641116) (lf 12819226791) (lf 12819226791)) (node (lf 12544182333624451366932) (lf 105561572671552) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1117028512710705334) (lf 138001461231642) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47832447049751) (lf 125351037141003) (lf 130849266532422) (lf 47832447049751)) (node (lf 12819292327) (lf 8412580083304722071596) (lf 12819292327) (lf 12819292327)) (node (lf 696349) (lf 1008923970718318668) (lf 696349) (lf 696349)) (node (lf 3277077) (lf 134701986283568) (lf 3277077) (lf 3277077))) (node (node (lf 6375596055) (lf 8043591147639215128600) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 981883680853753908) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 1026938371241181270) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 6493929528659879837704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 83568521052167) (lf 104463537602580) (lf 1368199)) (node (lf 58827831877675) (lf 1026915279751708700) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 8633941019886220738618) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 1103475376589717516) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 100064618446902) (lf 104464611065892) (lf 11879456909)) (node (lf 12953460911) (lf 131948912148508) (lf 12953460911) (lf 12953460911)) (node (lf 135254360342678) (lf 1080969472141819968) (lf 135254360342678) (lf 135254360342678)) (node (lf 2105533) (lf 137999447556128) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 1035947770391609434) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581209) (lf 8855401020266358947884) (lf 1581209) (lf 1581209)) (node (lf 1843297) (lf 1117018059967332428) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 16845881448) (lf 3195173) (lf 3195173))) (node (node (lf 87046201075363972785569808) (lf 837753098675372056) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907571875973) (lf 8855446060660679245876) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243913) (lf 8486529217773582450784) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391829) (lf 765686709349597192) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3342697) (lf 999873890375893000) (lf 548883)) (node (lf 15235113123) (lf 963853888912982040) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 8412580088802280210486) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 1053968765098475622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1663115) (lf 9328754716) (lf 8781442895090918227990) (lf 1663115)) (node (lf 97318390292645) (lf 100061195714588) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 981886981804605498) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023651) (lf 1103492969312894996) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 109960491597896) (lf 96764003139632) (lf 12013723795)) (node (lf 3959840803) (lf 1035951066443415580) (lf 3959840803) (lf 3959840803)) (node (lf 53332287234073) (lf 8043744296414825070664) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 134701315047462) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 819738698689249304) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 8043600170231632674868) (lf 12685107381) (lf 12685107381)) (node (lf 15504023779) (lf 1117012562409111636) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 134703731245130) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 666609716570521612) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 8412679151501408124952) (lf 15369281669) (lf 15369281669)) (node (lf 114912455598217) (lf 981884780365381686) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324271) (lf 1130496974085505032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253963) (lf 900814492534374444) (lf 1071939182069088278) (lf 253963)) (node (lf 3288719399) (lf 1116994970222805020) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 981890277923455040) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 137998776188950) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 125351037075467) (lf 936856480001867844) (lf 46732801187861)) (node (lf 12685058197) (lf 810742496564248620) (lf 12685058197) (lf 12685058197)) (node (lf 1126021967331868826) (lf 9150666034429723279432) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326217) (lf 1130517867088445482) (lf 3326217) (lf 3326217))) (node (node (lf 2214830107) (lf 774702704428941336) (lf 2214830107) (lf 2214830107)) (node (lf 175926222913568) (lf 8855337974269622157364) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 1080992560946430036) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 5682227753418909384712) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 76972793987084) (lf 11074117765)) (node (lf 1368229) (lf 1026904286380720152) (lf 1368229) (lf 1368229)) (node (lf 1053955576127045770) (lf 8855464076158700388406) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317645164718) (lf 134699302060040) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1140957193) (lf 900818890580885556) (lf 792721501253402656) (lf 1140957193)) (node (lf 35737416622125) (lf 1026930672914726940) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106488855) (lf 981890280339488832) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161192) (lf 137999044902938) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 100615582834835) (lf 136348502523988) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642742935) (lf 8486403088396713525292) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 117656200593484) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 138000521297968) (lf 3277079) (lf 3277079))) (node (node (lf 35736342749209) (lf 9150395792063801491480) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161584323) (lf 1053941275965423668) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 8855491115348650704982) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 675614716802023432) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 963853892201398296) (lf 81370840350740) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 819754091852234780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 102260219150394) (lf 7449731147) (lf 7449731147)) (node (lf 1153054011731837104) (lf 138001461116940) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14026940553) (lf 981884783653765174) (lf 90165859631140) (lf 14026940553)) (node (lf 11879686289) (lf 119852807913500) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 981894675969966152) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153058959936815292) (lf 1130496975964553252) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 18143619751945) (lf 1117015861950873696) (lf 18143619751945) (lf 18143619751945)) (node (lf 1116998272919437464) (lf 8634058105779951190060) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332689952801) (lf 126452293746764) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 134703328460868) (lf 3227943) (lf 3227943))) (node (node (lf 105563922038928) (lf 864774696976515096) (lf 105563922038928) (lf 105563922038928)) (node (lf 1026930679425286276) (lf 1026919679543509044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 1026943868799320160) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490135) (lf 882809989696618504) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 5534689831825006821388) (lf 1138821)) (node (lf 29140078338053) (lf 83571340050456) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 9150449851752004452406) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726061) (lf 9150666053121420951658) (lf 15906726061) (lf 15906726061))) (node (node (lf 81000833945388945089052676) (lf 9328820252) (lf 104463671820310) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 1053942375476805660) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178546321) (lf 8855473085556978401338) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056403) (lf 137998642249748) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 107764890779716) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1035953265466703900) (lf 12550856883) (lf 12550856883)) (node (lf 103972048106303450790821912) (lf 9150593976835685220424) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326211) (lf 134701315194918) (lf 3326211) (lf 3326211))) (node (node (lf 50031738724379) (lf 83567984214040) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787683500) (lf 837768492375031860) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15772475619) (lf 1080987063388209236) (lf 15772475619) (lf 15772475619)) (node (lf 3391797) (lf 1130525566220091472) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 675616915825278988) (lf 2483101701)) (node (lf 56628540203047) (lf 9150548914451132366872) (lf 56628540203047) (lf 56628540203047)) (node (lf 13960290440) (lf 1053942375477051446) (lf 13960290440) (lf 13960290440)) (node (lf 110621361578709332299202606) (lf 138001461084168) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044590002182) (lf 963864884028997639) (lf 765696604954247194) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 963875879145439260) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1053947873035124800) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 134700241584150) (lf 7986798647) (lf 7986798647))) (node (node (lf 83572884127876) (lf 131950455947340) (lf 936856481612562500) (lf 83572884127876)) (node (lf 30239992635415) (lf 8633895976193365557292) (lf 30239992635415) (lf 30239992635415)) (node (lf 794715) (lf 119852807913548) (lf 794715) (lf 794715)) (node (lf 3162383) (lf 1103512761998884906) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 8855211858086892765208) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575585) (lf 1008905279020564532) (lf 12953575585) (lf 12953575585)) (node (lf 1099004218327990436) (lf 131949851967572) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408193) (lf 5534689829625983565832) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 83571943637016) (lf 693635712381304852) (lf 13221798021)) (node (lf 1368201) (lf 1035911485635477528) (lf 1368201) (lf 1368201)) (node (lf 5436448843) (lf 8855473083357955145782) (lf 5436448843) (lf 5436448843)) (node (lf 62129856913457) (lf 1130484879725854732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2214731785) (lf 98965375320116) (lf 87967910117408) (lf 2214731785)) (node (lf 62126769446929) (lf 109959619084316) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215151174) (lf 8855464081656258527296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 1130496975696117792) (lf 2056427) (lf 2056427))) (node (node (lf 819738705199775878) (lf 1008923973335646294) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1581239) (lf 94566456328236) (lf 1581239) (lf 1581239)) (node (lf 105784551419033653416149022) (lf 119855223881804) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 138001864179780) (lf 3195163) (lf 3195163))) (node (node (lf 53328528777233) (lf 7896026202248525037592) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 8412679166894570913844) (lf 1613893) (lf 1613893)) (node (lf 130857387704486) (lf 8634085152666482901082) (lf 130857387704486) (lf 130857387704486)) (node (lf 3342667) (lf 693629114103578632) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10268778629) (lf 1053925884748972056) (lf 693636811892932630) (lf 10268778629)) (node (lf 6862972516324592599178) (lf 98961684070428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1080966172667117626) (lf 14027448523) (lf 14027448523)) (node (lf 1153054011597390000) (lf 1130517865075179532) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252833928) (lf 1116992772206690358) (lf 104464745283622) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 128649974677532) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 1080973869248512072) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018097) (lf 134701180829732) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330573015638421454856) (lf 1117018060974129252) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 172627285393434) (lf 8634112148975479734316) (lf 172627285393434) (lf 172627285393434)) (node (lf 123710025113761) (lf 131949851967564) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 134704133701702) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453030032) (lf 9150449835259330035736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 56630687899719) (lf 8855491096656953032756) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 1117015861346893920) (lf 1925227) (lf 1925227)) (node (lf 3211615) (lf 104462732296200) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 936823494653034504) (lf 286725)) (node (lf 2886000675) (lf 8265042148516679974936) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8043618185729653817398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 9150639028225121796196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 106507) (lf 94567328481308) (lf 738672808166719510) (lf 106507)) (node (lf 1417261) (lf 1035926877187244060) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1080966172667183162) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 1103469879568367636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1812127763) (lf 105562176585792) (lf 91266445000742) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1026938369496236060) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332425) (lf 1008916274136907848) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 134701181108260) (lf 17248821441) (lf 17248821441))) (node (node (lf 10268893321) (lf 126452897923174) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 9150666019036560490540) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153045214564843680) (lf 1035945568885194836) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375405) (lf 16845176902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3309935) (lf 6272559594774731063308) (lf 1335431)) (node (lf 12148056227) (lf 1035911484024717336) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 981884780365316150) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929895) (lf 1103463281693196296) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 94567664820362) (lf 126452897726492) (lf 82470351978518) (lf 94567664820362)) (node (lf 8707709976289488486564) (lf 102259682131996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1053944575842664506) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 1103472078725873686) (lf 2040053) (lf 2040053))) (node (node (lf 46731190509587) (lf 9060384844) (lf 12751536198) (lf 46731190509587)) (node (lf 1482805) (lf 1080990361923141660) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 9150611991234194735176) (lf 6107586587) (lf 6107586587)) (node (lf 3547567) (lf 1103512761730449446) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 1026904284635299864) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935583414) (lf 9150449850652492824628) (lf 105565935583414) (lf 105565935583414)) (node (lf 1876069) (lf 1080989262411497556) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 134706147213400) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 738667310608580620) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 8486511163792654336024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 963870384271835190) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 1130514566271811592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433739) (lf 1035922481355735084) (lf 909811793030365210) (lf 1433739)) (node (lf 11745452199) (lf 1080969471201902620) (lf 11745452199) (lf 11745452199)) (node (lf 5973385237) (lf 1053947873035190336) (lf 5973385237) (lf 5973385237)) (node (lf 16577781975) (lf 1130494776270176282) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 123154362794068) (lf 6980042822) (lf 1237015)) (node (lf 11437512780695877238806) (lf 8486340038001930223660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794701) (lf 131948912214092) (lf 794701) (lf 794701)) (node (lf 3326223) (lf 1103492971191943216) (lf 3326223) (lf 3326223))) (node (node (lf 6375612447) (lf 7379508360984463310872) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 1116991671688069172) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616103) (lf 8486529212276024311894) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 666607518621007880) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 819738704125280280) (lf 792714904183635988) (lf 581639)) (node (lf 96768164659336) (lf 900814488306286620) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 864793388137316410) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 1103472078054785036) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5436219409) (lf 1080962875676033076) (lf 1071944679627227168) (lf 5436219409)) (node (lf 11216124835161333661712) (lf 125351037075484) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 135254830145746) (lf 8855491103254022799424) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056381) (lf 1130517866417356832) (lf 2056381) (lf 2056381))) (node (node (lf 1253401) (lf 117656804900950) (lf 1253401) (lf 1253401)) (node (lf 1581237) (lf 94566456393772) (lf 1581237) (lf 1581237)) (node (lf 123160269373646) (lf 123153758814284) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211553) (lf 16845881432) (lf 3211553) (lf 3211553))) (node (node (lf 87046200935750735069642768) (lf 8855256894083166552088) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 981883683269722164) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 8855491117547673960538) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 720650714149552136) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3539301) (lf 909801897425715208) (lf 286731)) (node (lf 15235063971) (lf 9150485864056349065240) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 864791189114060854) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 1117018060370149476) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155211) (lf 105562444922908) (lf 8191102048734865047574) (lf 1155211)) (node (lf 26941055082509) (lf 837769590141796380) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901283135817486237712) (lf 8855401027962940342330) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 1103478675661520916) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 1080969473014235200) (lf 104465416519728) (lf 10403094675)) (node (lf 3959873587) (lf 1117012562409111580) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 1080973869248577608) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 1130496976098770982) (lf 3219847) (lf 3219847))) (node (node (lf 10805780617) (lf 136348502573176) (lf 10805780617) (lf 10805780617)) (node (lf 9224218816401005428890) (lf 7084369478396991160372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7181475939) (lf 1008926169741606996) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 134703731114058) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3457393) (lf 666609715362562060) (lf 1335443)) (node (lf 15369347237) (lf 83571340115992) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 1080963973643862070) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574767) (lf 1130491476527284232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 253969) (lf 131950724382748) (lf 82470352125974) (lf 253969)) (node (lf 8707709976289488437388) (lf 1026922976333217820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 7896107289032050409536) (lf 5839151123) (lf 5839151123)) (node (lf 8121147495) (lf 1130500273559961622) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029701) (lf 119856096297036) (lf 12751536216) (lf 29138736029701)) (node (lf 1387137825643986964) (lf 1117024657037197340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 8855491107652069310536) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 138001461362730) (lf 3227913) (lf 3227913))) (node (node (lf 981886983751221386) (lf 83571339657240) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1581121) (lf 8043681235024925491252) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 1080990361923141716) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359035) (lf 134706147213416) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 792710506137124876) (lf 11074084997)) (node (lf 15503646887) (lf 8486529178191163850776) (lf 15503646887) (lf 15503646887)) (node (lf 129207314768067) (lf 8486511180285328752694) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796782) (lf 137997836812296) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1695919) (lf 1116987274648551468) (lf 747685504979615776) (lf 1695919)) (node (lf 16040452263) (lf 109956800512028) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8412679173491640680512) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 1130514567479771162) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 126452897726548) (lf 114356189331536) (lf 84022336846697872777953286)) (node (lf 12819292311) (lf 8855301941074556616748) (lf 12819292311) (lf 12819292311)) (node (lf 630813) (lf 1026938369496236108) (lf 630813) (lf 630813)) (node (lf 3162391) (lf 138000521166896) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 8412526029114077249560) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 1008905279020630068) (lf 5570601027) (lf 5570601027)) (node (lf 65428391780391) (lf 8855473100950141190230) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 855766401699463176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 83571944095768) (lf 882786895523250196) (lf 1122313)) (node (lf 58827831894059) (lf 1035922479140667420) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449747535) (lf 8855301948771138011194) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 1130496974353940492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 100064618512438) (lf 104464611213348) (lf 14026940557)) (node (lf 16174686383) (lf 136347495530524) (lf 16174686383) (lf 16174686383)) (node (lf 135254830145686) (lf 1116998269160849472) (lf 135254830145686) (lf 135254830145686)) (node (lf 2007277) (lf 1130534359092019232) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768329) (lf 1080983766665396314) (lf 18143619768329) (lf 18143619768329)) (node (lf 2040001) (lf 9150548925446248644652) (lf 2040001) (lf 2040001)) (node (lf 6510338081) (lf 1053968763756265548) (lf 6510338081) (lf 6510338081)) (node (lf 3227941) (lf 134706147868782) (lf 3227941) (lf 3227941))) (node (node (lf 123705863905425) (lf 837753099212242968) (lf 123705863905425) (lf 123705863905425)) (node (lf 125357748953282) (lf 8486529193584326639668) (lf 125357748953282) (lf 125357748953282)) (node (lf 66527500755017) (lf 8634103170363527299168) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539285) (lf 792708305905909768) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 74773770731528) (lf 548899)) (node (lf 1351717) (lf 1026904284635693080) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 8486367065097252634678) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224435015574619766954) (lf 9150666050922397696102) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1155085) (lf 5637373959) (lf 104463671541782) (lf 1155085)) (node (lf 103915728511147) (lf 1008906378532012060) (lf 103915728511147) (lf 103915728511147)) (node (lf 132506252353743) (lf 8855464078357723643962) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 1103496267847827476) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 963880280480464968) (lf 1071953475719970864) (lf 14161207443)) (node (lf 12550840499) (lf 1080987063388209180) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769369) (lf 8265105225299742343240) (lf 66526963769369) (lf 66526963769369)) (node (lf 3285391) (lf 137999849930790) (lf 3285391) (lf 3285391))) (node (node (lf 50029859676187) (lf 837753097467166744) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 8412535051706494795828) (lf 12685107373) (lf 12685107373)) (node (lf 15772459235) (lf 119855223881812) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 138002266128458) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3424627) (lf 8191020978444014092300) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8486466127796380549144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13960290500) (lf 1008906378532257846) (lf 13960290500) (lf 13960290500)) (node (lf 69826438291535) (lf 1103478674856214536) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385055) (lf 94567060308012) (lf 855771900465643546) (lf 385055)) (node (lf 7449485359) (lf 102263037575196) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1008911876090331200) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 1130514567211335702) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801122309) (lf 126452897726540) (lf 107758045675588) (lf 46732801122309)) (node (lf 12148056213) (lf 9150395803058917769260) (lf 12148056213) (lf 12148056213)) (node (lf 1126021967331803290) (lf 1080973870188331080) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178765) (lf 1130525563669954602) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 7895981166252251250712) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 9150485879449511854132) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 1117021358502264916) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 5903588682303826657288) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 5903633724897170210836) (lf 13221601413)) (node (lf 11208532105) (lf 8634112137980363456536) (lf 11208532105) (lf 11208532105)) (node (lf 1053962173398212746) (lf 9150611981338590085174) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1076488969238724782) (lf 137997836943368) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2214731789) (lf 98961147199499) (lf 104464342777888) (lf 2214731789)) (node (lf 35737416605713) (lf 1035937872303685660) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470535) (lf 8412724209487914467392) (lf 52232641470535) (lf 52232641470535)) (node (lf 206716307161176) (lf 1130534358689366042) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 118207768879251) (lf 136348770959444) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802505322663) (lf 900814491930394668) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701903) (lf 1008926169741606988) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293463) (lf 1103512762401538096) (lf 3293463) (lf 3293463))) (node (node (lf 18143888220177) (lf 810731504266543128) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235326147) (lf 1080962874132299828) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 9150639020528540401750) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539273) (lf 8191029983444245594120) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9740205138888510980100) (lf 1008889888475185176) (lf 909808494495481876) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 864790088797028380) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 1008908577555447866) (lf 6375989319) (lf 6375989319)) (node (lf 1085498367919390896) (lf 134699570216972) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879587985) (lf 1026920777309929479) (lf 90166933372964) (lf 11879587985)) (node (lf 16174686381) (lf 123151745450012) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882133) (lf 1008916274136842312) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640414) (lf 1103478676735262756) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48930482233365) (lf 1080989262411497479) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 9150593961442522431532) (lf 1531963) (lf 1531963)) (node (lf 6510288929) (lf 1080992560946430028) (lf 6510288929) (lf 6510288929)) (node (lf 3260711) (lf 134703328591940) (lf 3260711) (lf 3260711))) (node (node (lf 123156108083344) (lf 7896071238244798824472) (lf 123156108083344) (lf 123156108083344)) (node (lf 125357547602052) (lf 8855473082258443518004) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642313) (lf 8634112177562782056544) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 104462732017672) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 5682263784414951669772) (lf 1204357)) (node (lf 55528894341157) (lf 963853888913047576) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 864791192469504054) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177957) (lf 1117021358905032810) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 117656804573212) (lf 1071961174986047510) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 1080963973643681820) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353681) (lf 9150620990736868098106) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 1103512760522489876) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1053952273028038728) (lf 107764890927172) (lf 1220629)) (node (lf 12282388627) (lf 1053967664244621340) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1008916276150272072) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 137999850078246) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 83568521084952) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405495) (lf 864790090139303988) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 1117015860944044116) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 134704133898320) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 855768600991186956) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 963853891597418520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362699776136) (lf 1080963973643927606) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192090855) (lf 1103489669972656136) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187979) (lf 963864887317676076) (lf 792718202718519322) (lf 1187979)) (node (lf 11879702699) (lf 981890277923356700) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 963875879145603136) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 137998776467478) (lf 7986667575) (lf 7986667575))) (node (node (lf 98966248267922) (lf 131948912148491) (lf 107759119564868) (lf 98966248267922)) (node (lf 65424633159703) (lf 8855256905078282829868) (lf 65424633159703) (lf 65424633159703)) (node (lf 745557) (lf 123151745450060) (lf 745557) (lf 745557)) (node (lf 3211535) (lf 1130534359763107882) (lf 3211535) (lf 3211535))) (node (node (lf 2214830101) (lf 9150359763266782461976) (lf 2214830101) (lf 2214830101)) (node (lf 106115691323553) (lf 1026919677798481972) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074083391570215076) (lf 136347898544212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 5903624711100845686792) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 83572212072472) (lf 855771900062990356) (lf 1105927)) (node (lf 1450149) (lf 8855491081263790243864) (lf 1450149) (lf 1450149)) (node (lf 44535388921869) (lf 9150620988537844842550) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 1103466580496564236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 963869285364187188) (lf 909815091565248544) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 5637767196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 1026926276613275712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 1130500274231050272) (lf 2056411) (lf 2056411))) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711688375) (lf 963864884029325356) (lf 16711688375) (lf 16711688375)) (node (lf 123710025195735) (lf 1026943867054456908) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 16845881414) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 8264961083723387158552) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530236715075) (lf 8855401024664405458996) (lf 55530236715075) (lf 55530236715075)) (node (lf 135255434215590) (lf 1008926171754922074) (lf 135255434215590) (lf 135255434215590)) (node (lf 3391821) (lf 693629115311538184) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13490004101) (lf 1080947482513244184) (lf 855771900197208086) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 963869282075574300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 102263037722682) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 134699570364428) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 100064618856502) (lf 104464745431078) (lf 1204243)) (node (lf 12953460881) (lf 131948912214044) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348761) (lf 1117002666804346952) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018081) (lf 137999715713060) (lf 17249018081) (lf 17249018081))) (node (node (lf 84122774184073) (lf 125353386295396) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414162721943142426) (lf 8855473077860397006892) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345375905) (lf 136347898544204) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195179) (lf 138002668585030) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 864774699795087384) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1053941277307781172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 8855473108646722584676) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 882780298453483528) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p30545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21243a74f5980c600f406e816f1d4301cc05e8ea10e553ca632e8f3a9e1b20943b041ad8dce1b9437086dd035a47bc04792070f2a0b348fe82a704220a1276bc6e107760d341d34795a40e3c34794820100ca06b414386e70dca1b843ca80af016e478c7778ec11eb20a9c16483ad07520cec1d792008f2b06b43ca8f5905861b8417983a88f2b481c7868f29040247bc04781ad050e1b9c37286e10dba0b4c15382c9050a00bc7d88ed701121e5490580e303d23bba906c4e702bd1e5637082c90dba47bc0478285004e1e5423380d0a4170ad403286e1017a477c3a083af0e260e9c3ba833b047d48268f083af06760e9a903d1ef00aa1e54902c08f0145230e4618770a40707240a7520185be465c11f51ff90921dc28fec2c30dc247c61dd83a88ebb212c3ae51ef835a396416186e1075206b41dd8e598dce1b9437086dd05560abc04982c9105d1e560d686e70dca1b8436e80bf01860ea417c879505560abc417c20b05091e560d686e101860ea417c8f59075e20bc06280bf050e1b7c36e80ef01d603a422b8fa31dde39647cd91e3069a01840468f29056a1e528e9c8490f953cfe425873e9d831b8416183bf07513a163b281e6835b476479f86e123de07a477781ad1eb20eec1d3833b069e0d347608f2900c6081c15c825f04ca08fc7868e590ee200f406e816f0e161cac03941e98dc20ef41d441ada3b23cfc0f482891e1a0a2c7428055011e0acc37086df1dde478c1318e59014220bc0d6833b069e0d3476b8ec11e52041c10391d2a3df07a48ec8f3f0186031c1618f5905120a2c7868e8523db015405051d380ca05bc0a7823f1f531d54412877696eb053c0398b458e9e230e424872a91831d9c3a5c84b0e9507a637081e91f520e9a0f4c6e123f60ebc8ec8f3f0dbe1b848e98b450dba2dd413788c3118247b404580c3019e0b0c7ac81e9077a3bba8edc8511065474e8ec91d31e7d476637086dd012647ba8e9d1db075e474c8f686df011647647d691f10186031c06782b1059a0b0c7948f5900ca47fa8f8c08b075e01ac37083ad06760d547948065040e0ae411f87710eea1c2c389878f0e8247c47ac91fd05bd47c68f682ff077e3bbc8f880d108ce11fc05e80e51f4547c6777808f01223a1476b81b3110d476604591db23a601ac8f686e123b247c41d6833b06aa3ca40328207057208fc3ba87130e8202f406991fd077e3bbc06b80e51d0a3e8c04781af01a23b5c23e852d1f3547f60698f5901b2037c7428e5923f3023c8fac04b014947c636f86dd018e033c0d791f4a3b747c48e9d1ed0dc21b7c76091db1f5a47f41d480cf059215ac79f84cf23f203fc08391d2a3fb476c7d68ec100c647b436f83af23fa030c06380cf05620b0c1648f591e7e022c8ffc1e90f2a3bbc8bb8fa2a3fb1b848fd51dba3b614b48f38ed6a3f70d741d651f980c61b841d383a906760ac416681531e521d5c103823f23ef1c6c3bc51db8dc21b7c7cd80950a46476a8faced70a5a115c7cd4819909a20628f9c779017a1c6c3a251f18dc20d3c1d341af8dc21b7c0d751ef85920a028f6d1e31dde479c76b81c91d8247ae370834f23d30ef41d351e78dc21b7c8f2c0910359478e37086df0386071476b8ec1012206ba8f0c207047d06be08981aea3bf0b7c8eec0bd0f1e3a86424873c8f2b039c16f878f0e161cf405e846b1f1507a637086df01c60b7c3c787950e161c5c39e876b017a47647d685670ada07a475091db835a3b5a750c1b103663a8474280530141476623b8f8a905f1b8406183ac8e4b1c9441751d78d5a1be48ead1650da5474e7d88ed69f530d3c7d44fb18dc21b7c04881ae9f530d347948fa90d3a1a6c3498ec11f62176c27691d309aa3e2a8e9cb6b0b923e2a8b4c6ad22d1474637083ac8f5b1b8416883a88e4f1c9c3d651b1a3621eba8e7d1bd2387470c42751cd8d5a1bea8d5d1ab0f5d472e36b91c9865a471e41f91c5909a1e72391c8410e461efc1d851c38e5220f436b51c18d4e1bf436d51bf8d5a1b5a8dec6b90df546ee39487bb076546e61d98345236f1eec3d2c8510f4946d60ef83b28f3f1e7c1d987230f7d46ce42791b190a21e6a8d7c309065946b60a58344906f20dc34351ab90a220f28d4c6a70db5469e39187a906890c16421879e85e30c1417880d0a34b0b2413e51a3858e09fa415c6f70cc6213c428882aa3431ae41a1519f803e00c41f8519d871a4654049820b059209fa6b5cd6b233a17942f88d72a33b35ec2f38d709ad735b46b585eb1ad1466e8cd9011082a40228cdd19120261064803519985c2465e3b888490f1d0e3e3708397071d4656370838ea3270e6437a51918852104c806418980d203c40c48084a31f1f448c6c8250ea9083e06480cd00690836106820f0d49462e078818303e94626339867d058a461e24380d0a30b1a5434f84eaa3072d441cb8c70a30303dc183517f8f9621243f0517d858a1952277c4ef0d2e13a22bfc57f0de945ee723852d1ca545e635582330b8145ce04a83d322e545de2be847f0acd45d603480f5086a02128b9c47d08a545c6108827ca2df1b542d6916d907e20264268808a2d7124c24d80d0a2d31b548b3c6f922cb20f48b1c851109d458635885050dad457e35986d6a2bb1b5c340832aa2b70b643335159861e0dea8abc211058e09428aac2d90521) (ReplayFast.packedGroup 6 0x466607380d91e361c5c7354f7f8eaa06b47a7c5d10b8e3e1a394c729109e1bea794c68723b6201a768c0d301be036471a91f91cdd3b3e0458065040e06bc13987731c2b212c3bf4b89a4321dd25a3c065035d028604780ef01411d567d081ad01560adc90786e50dc61a6c34985e31e521d540478b47050e0a2470a8e610cf203bc38b8b890bfe47b47814b89a46a2e2436f86dd1bc218ec41187130eea06bc76385291e313856144828701162e2415b86df0dba197c32e923b05b609b470a8de11d9e18b40778ed1017a067c76a4ed1811e2e243a087130eea06bc8f68ef09d9f022c5c48f1b1efe3b440d78479242a1dd2730c6e10dba47a47084b478eaa3ca4045920f17121a4c34d85e31f4206b405582b70dca1b8c5a38ec7040e06bc3b887730e161c3c3c7877f04e617fc76787170cf23b44073865f1e9d2d1e372920f0d261a6c2f181ad01561b8c5a3867911a248e25bec6291bc92d1e7948755241e1a4c34d85e3035a02ac38b921d168e48e432e8f96968f1b7c36e85ff0a523782464cf191c8e06bc06f91988eab3ca4045920f17121a4c34d85e31f4206b405582b71cb247ac91e8b47051603643aa80cf11912d1e0458e6b1cc239940d780e3038647ca464c6e10dbe1b744648b73168e2df453785ff033a115c767523d8dbe1b74233923523df025422b4b838dba2df45c1862911951d5615b86e10dbe1b745b98b4716fa2e0c3148754814b015c0524f298dc247bc90786930d36178c7d081ad01561b943718ec91e5219d491c523b8dc21b746508629193548e637086df1bc632740ce8b26a46f025423e84568e2f11f438b523588ea11e47bd52158e26067c918471f8faa02f438f87468e371dc43bc870b0e361cac3e99214a4671c4c918c741017948be72582b70dc21b7c9098ec91e623cd471a84790cbe378c64e819f245b02f439e87410e161c4c39587cf242b485403b522b90761f3a3aacfa10dc20ea41d683af06760b943c7870b0e7a1dc405e82450ea947be164918b869e0eb27aac77910021f4a7a7c6e10dba384464e826d05c139ce3cb82e0971301940338f168893022c15b86e10dbe1b74224846f0cbe38446f18c9d04da0b843c7870b0e7a1dc405e81af0eab067c76344498dbe3c6c7bf81af08f21de438d87d3080210141e884cf1f1a120c2b543a1a3d63ba20d7c207048102ae90781ad1e22019415e918b074206bc05580d3089201ac9068f2d040e39cc02587551e96039476f8183010a10245c48f511eaa09043bc871b0fa63d142028ecb89a23d3a5c4c2bd00ca2e243e9871b0ef247ba5c4d18b00ca2e242418f451e9217441e884008eab012c1038fa11d960af491587730ef21c3c38d87550fa63d4423f918b00ca1b7c38b8f490ad6133c7a285d107a2101a915c2bd00ca47ba739ce3901ba47ac76f4755811e1dfc3ec922b0e2e3d242ff8273050e029238bc08f0dbe1b7422b4449835e034c05781ad241e3c4415e80651d5e483479682071ce638e406e8edf23ce1124765823f020e1ddc38b8755029e059c914c3bd03e939ce1d0920d035e034c025808f0dce1b941318e72a3d309b464e4e73854e02925c2c3d109b6101a0d7c3a1011e483c78881ad23d248347968b7f019e06bc5c28e72835f081c15e806523de3e84765918b057a019436f87750ef21c4c38d87410fa602f40d781cb1dbe3d448bb8b891e952dfe3708b7ea41b1b841648b7ea3d31b8436e808901163b2c7968fb1059200bc1424e73a3160af403286e1017a1d04389877516d60cec1d682c91e5a081c8f74b6b80ca1b8436e823f23c207fc79682c905091126370833b23d10e860d6918b241e3c4415e80650dc2396473991d9010e3cb41d08b6b241a02f41d680c7035e3b7c5c28207057a019436f8fa11d963d140e585d11ea209048bb84491e9506be0e181c51d9606bc757520d840e0af403287410e261dd48f7c2411eab171c7aa4b6b87421b841d38e7301ae0ef476f43a1a41e06b434d86930bb647bc7a58f111cb247647968207057a019419d823f0eea1c4c3a087730e1e1f64739808723161b7c34e8693245202f406b80d51dbe38e48bb83a11ea23abc1318ef91eaa0a342e38f4f09d6134c5b5518b88f23d121d0cfa11d9601ac72c91d91e5a39cc04386df0d3a1a4c8bb80f91ea211ec05e80d51c72060c915918b07420344015920ca45711ec23e8f491e8a17fc1e8852d089548a636f8b851f423b2c0e581c31ea245dc76f51ef9e2239648ec8f2d040e0af4032833b047e1dd438987411ce6021c06d846f017a2e147d08ecb039611247a84fa1812206ba224c08708de1de438d87d30ee61c3c3ec8b8909063d247a285ff08be0f442244b8988de019436f856b099e3d3c7a284130ba210125c2d1e723dd2dfe8fd83a891a3197c32e8fa091971b745bf8b891709232636e88d1119618c44644b898c622e22913c073000a053a171c2e30179489639c922390961e42910c095243f11f40685217a42e02f2676c83b0ea5338e36e8ced19ce18c4671521d8dca1b8c33a521b8ea6486641d8740a42f1d0c8c6814e85c71d1417187978e361e5a75dc1c903963aea90ac00908013ad615b91df00c6019c75a52138112022c7644e4b81ce037c7255211811e0292907c2cd0dc2481e1a683aca3df3b2c0e48eaea3c73b240e48eaa8e9f)) (q (ReplayFast.packedGroup 6 0x3afe32c864e9d471adc2aa86fa96ff3a8c5bf4eb586160caa755cf6108ea3dc2754c51118793a962f3916e9d470b4416180aa9cc30c3c1be484f90a2213c8e64e5986160df43d78851107a1b52725d17b1c5538d636f86e30dca1b748bb84871c4b19f43294e118d361a4c36e8ceb8bbe195a671c48101a1338615982b51e1d316e243856697ff38bc7bd4bfd8dc2462a5c1c0e923f10b8e36e864f0cae196423382e2930326044c2c2d116fd260616980aa91a30c2c4c048c99d8a3a8c0e18ea490473b740e181c51d923e84755477d90921df23aac09305921b8436e8281050a0a1c0ff920a8ea72e248f0471390761dd2385c7690b9f20ec39742dd82de079216dc063017a486c0a940aba41e06b437086df0dba1a6c34980ab056e1d5416d85cf1e323aa48cc809500c6178c78b8479241a3c3c04582dd074e0cec3858edb03d2033c22c80311f623b1c0e48107017a1d04389875302a6133c26d856b1e411c2e045847900c60adc37286e3038a19d4792865d0b8a39848ee42dd8b9e483c16d8f19035a02ac3aa920d1e1e022c78b84790d261a6c2f191991d520b7437286e30dc20ebc1de8edb038a3ad433a8f2504da19742e28c9c8b9f019416e82db0eaa06b405582b7241e1b94371869b0d2647b438582630cea176c2e78eb71c8e3e5c32e85c714b205bc77281e905923ccc73088c88b9f098c10b8065056e1b8436f85cf1e9e208c5c18e59045a1c5c4688e19130a378c64e8bf70c664774185819f13030cac8d8837c919721443d748239e9e48342e782b71046197491d826d1e75208e8f68e19130a39843198e351d56485476e81e9077a1dfe06181f48e170b7416d80ab241e06b437386e50dc61a6c34986750bb61c2c784920d0cba171c1538ef51cc22e0a385c6e504ce1b9c385920d054e1dfc32e86271e760a245c1477f812a232c144828f1cde03a48fa470b8402019415b86e70dca3dfc7cb877f04822e0c32e8771054e1c2c164878f03d20b840718ee48eff0a1c14491d91e651c3e20d8f908b9f037c06c8e4b0e2e389216ec755035a02ac90782dd1d7e3aa216ed20f01561a4c0d6869b0bc60b7437286e30cea33aa16ed20f0d261a6c0d680ab05b61b842e783a706761d5416e80630bc6022c15b820723c21dcc387877f04e61b9437186dd0cea338c5fe82d91f0e174470842dd8dc22ffc16e8a571e650b7603186e1074e0cec0d682b70dbe1b7434d8693012a178c62d80cf059211647878f31006211e42e88fb119c2260412291e30eea1c4c3a08823017a0b7431d4c5b8dc20ea25ffc6e11d56295e16483a88b9f1d5437085cf14ae2ffc7554a578b9e0b6c055920f035a1b8434d86931da2178c52b8bff1e1d295e36e86df012a018c15b91ed06ba0ef48e880cf059211647988edd00620f2423c85d101c607147d88c5b14ae052c20387cf242648ca768c6e11e662ffe16491fa8b9f022c3aa80ab241e06b437286e30dba1a6c34983bd0cea176c6758ebf17fa2ffc0e280e30b9e11e47c34e2f8dbe1b748f74ceb8dba3c9432e8f170b8a3842390c0e301be38ba16dc0ab241e06b43908ed10bfe33ac07182db077a2ffa16dcceb0e423b4410381ad0bfe019404680ab056e1b9437186e10dba0e9c19d91e10ee61c3c3bf827305ae0b6c33a8ce699d706b476885ff23b61c8423a808d01560adc90785cf038a07249048bff077a1b9437186dd0d361a4c33a85db19c60b6470885c723ce3b52671c6dd19c2338c3158ceaa413081c03286e104e61df43bf870b0e1e1e3c3b9920905bd47b6370836d1ddb0d841d34bff8dca1b8c36e869b0d2619d42ed8bfd1dd9173e1038065056e1b8436e920b017a0a2439e87410e161c4c3c78775035e47842e785c706760cf41d383af06de0d9c172862b17fe387c19591eba38e1b52768d1db0e4201940d68475011a02ac15b91eb23b23b448f68edd038a02f43a087130eea485471a82631e763bd42e382010481485603281c5017a1d0438987750e7a1c2c395816f00e6001c79d85c7048147b637081e9077a030c1d3836103e93b468ec8ed0a3d71c8403281ad08ea02343aa80ab056e1b9c372828723d60a9c1318f3b1c6a197406f91dd23ce478a8f5ce59011e0a1c8ed8721035a11d404680ab241e1b9437186e10dbe1b7434d869305920a140f4802f03fe3ec4762920b01c619d42ed8eed0cba171c6f18e11088a35c2762c1c503923b128edc721035a11d404687550156483c37086dd23b63aac04982c905020a140f48287005e07fc7528fb101c63a8c0e1920aa3b717fc75f51c98efe488c1704ebf8dca1b8c36e869b0d2619d42ed8ebf17fb19742e38e10831301340c44721835a483c055875523b63c3c2ff86e123d63b6c1de83a706c60d6c390479da3921b52390c6e50dc61b8436e869b0d261a2c33a85db1e4a19747088ca31c3a2ff467185e706160ecc70287bd0b761c8410b879d065547ae0d6920f01561d548ed8f0f0bfe3aa40318475011a0adc37286e30dc21b7407181c5017a1cf4385878f0cea3c9432e91dd05ca0a241d78ef1074e098c1b08e3302de297a8edcea900c611d404682b70dc21b7404982c905020a14143802f1f623b1c0e481e91db6038c8ee865d1e493dfe78c85d11ef51d563aa8f7f23b547a64258738a3bb477417051dba41e06b478b85c51e49) (ReplayFast.packedGroup 6 0x66c33c81ad013e0aec20b848308ce02240c980610d361a4c36e86e10bc607942ff81a1017a067c39c8ca70c56328a0f2c0611e923dfc22441a18e8220ec3e7873d10921f8420b80610dbe0f4492e83ff0ba2133c78885650cbe39a20cdc3a10906066c0d08ed71ec106860d083a1090e06b404f847f0dc61b9436e86e10bfe329c0f28c9b0c5619cc65141e58d361a4c2ec41a183360e8424180cf0dc206740d085291ec20eb41d48ec106760d541d78ee503ca3ada0cdc3a1013e120c06786e10336091c8f88f60848f0e8424386930d36178c0d680cf0dba1b842ff8c9b0ba249a20cdc3a1090e06b404f82bb0906119c067808900c21b840cf80bd0e8220ec3e7877524d6081c2e8925d048e49547b0409f813e3e849078f2e813f0e84243847f0dc61b9404f8679082e06b42418467019e03240c9869b0d261b7437085e3052a0a04143819b033e1ce43f1c5d119523c4239cc6e1247632720cdc71f011201840cd8f490cbe477238fc2b7057a3c4214ac06100de3cb478785d1245d027e04f8fa11dae3cba04fc3a1090e06b42418467019e032404480610d361a4c2f182950fc61ce404f87711e5e3c3c76082bd1f5a208c38f409f9cea027c76081c31cc91ce622f87388fc71b743708f331efe3d84140923b07520bec64e47398dba1b8463d8c7f0c6231e214ac3a108ce033c04486e1033e067439c8295013e1dc48f88f2e813f0e8424381ad0906119c737809f1cd51ce61d08487035a120c2338f331e32027e15e809e852b00e41e8845f013a1cec39c883b10961f3c3f182949ddf01b416080d09dd31b7c34d86930dba1b8422185e31dea45dc7728eef1db617fc7744ef59f1a3e8c2ff8ef49dbb1b7c76f91771e9539f636f8e7d22ee3b743b88e649cfb39f43b88f349deb1a6c34986dd0dc23bd478d4eff859e389273cc00900ed39a62b68490852b018436f841707fe47d4246419b8112018405e874110761f3c36f83d1033639a4067856b099e0a541ff4e6981261cf4424872b00c21b74370828504163bc401e8077052b106c78f419b87a2024c03080bd0e8220ec3e786df0dba1b842e88407099e15ac067828503fe47ca04fc0930112018405e86dd0dc20afc14a877105020a1414381ff03363dec39f884b0e1a1cf442487370112018477f8e79007a027a0cdc08900c202f439f884b0e1a1cf442487371cd200f47818f191cd60f440cd4f0380c23e72734c73f10961c3439e88490e6e02240308f031cd20f4401c819b8336026a7d6c0610dbe0f442e8840724ba133c79a8f7188fe15aa3a2c2cb23b5110e34d86930dba0b1467543a1a492148c9308f8308863dc47b487451d76070c1d047459f5a1d1415d8479011201841038f9d8ba247ca7b8c0d501c23e72654c6e30dca1b7437084890cbe19e465486311945110e92485231f5a3e0c23c8f371ee2110c7b44f718a463cdc93080df248e0afc7a84ef58bc63ba62e88c9a8ee30afc8cc4745a41e3c82221c08900c21b7437080931dea0b248ec8f21050a0eb41d48287057a07fc19d83af047e1de43b8880110921d143c780bd05be070c7a88ec11dd1027e04f809b0886066e0cd80189dcf3dc47608ee6a4db47c47af526b8dc249a68f88f12a4ab0cec1d64f71812a1b7c36e847d01f6495422c41ad835a3dc2923c0950dba1b8406980df01aa03849238285004e034423e8f4b233239f204fc039013d499e03091e0a4931b7c36e924924c149962e787809c5f1214717526381be11c491952618a4614a47c9525d88d201841e8925ca4bf018492ec4170801496e8f087710e36495e42485c30f1e495c32740a5850e029292cc0df08ee1724919524f8dba1b840498285004e1b9c37286dd0dc2024c140828501a2082c92752578cb20b9292ac02901a1494e8f78f60a4a3120434d86930dba1b8416883ad0cae0d542ef524f81de0aba926c6e101261b74165828500661b7c2428458a497120434d86930dba024c77a82cb19d5492604a848508ad48fe05e803d247d3e7674087171f39491e79b8e6f1e6a14b438b8f32a48b1d1c05e52439e5e0aec7b85241817a48fe39e88490e5601da91ec06102de054291cc061006e01da91ac5ff089548ce20e922d80c248b20f2c16f03c9489e39e80bca4474744797521da3ba3cbc1448efaa4333dc415e8f12a42b17440d751f3a3e60902906c6250155482e2e38f6ca413213441a8686a3db01848f651fb8b9e1e4a8fcc06100f547d6267856d0ac947b601e8072a3c705bc06e82b516e9476e2e18656a3a30acc7a051bb8aea12425bac061237620043bc823f0026001c5ba51bb80c21ccc3ab922697132e241224f3f99da1d7a77cc019017a3cfc386478590021e12417c6dd0dc23be47968093105d46c61628656852b082c14a47d58f721f528ccc08f0dba1b8414c8280a3171cfc05e517b858a19ca7d0c0931de90a5636e86e101260a541414f978b9e1cea7c8c2c3075109c604582709f0f0afc1424ef58dba1b8477a4f4f90a63cee42687b083cb018406e81c503ca053c67687688f0720943c14f2583e21622784c8410f7d3bd610882c705093b56336865290af1ab436a47afa3761eba420c843108120163a280bc8feb1fd440288568fdb21343f64ed182d20cb2764c30b06593b1e077867c96ff479c5bf4ec5a38e0caa5bfcb7f1d99))) (q (q (ReplayFast.packedGroup 6 0xb8c9338f1885c7022403080bd0e8220ec3e7873f10961f6439e88490fc2105c04f86dd07a2497422583ff0b86133c32782e30cb209b4248856d15651f2e06780611e920f441ff84db17fa3aba397c6e1019e02941d483af090a032420b83a10112018436e8c93050a0a041058287192a20bc15a8f191de200f403b872b0e5e212441d87cb0f26497417385c31d7d20be06783a100c23d2441783d1007a01dc39588490f963b2c1ff4c958dba033c06486e1082e0ea41d78c9305020a1c03080bd0e8220ec3ba91df16d7033c37083ad067603245b58f109927018436e8f2d1e1e0ad405e882324ae1cf2052c0cf0192105c1d0808900c21b7437080a51e5e0a141058f131e823bec15a923e991b19f432740a5890a031406780c9082e0e8404480610dba474405e873d12d621242e187e10c9e19642478f611e82117c22d91dd1cea02947ae4bff88ce11ac2348bfe971313b42b54b7387a248d2559c6df0dc232546488555191925b60e58f68874309641d0496b8e8220ec3e7925d1ec10e868fe83a08ee32e2405e446f857247821d0c09f07423d8c07d846f08ce1dc2237c3a11ec603ec04f846f1ed211fc3b8446f87423d8c07d809f039611bc3b8c7471ebe06b478986df0d361a4c36e86e10ba2178c4b5896d1bc2324c6f280d10c520afc6f18f2f05d609b45b947478dba0b1476a446f87423d8c789808900c211f42408f611ebe48640d683d10ba202f43a0883b0f9e100420e8f6c888703ec55943a188de3c4c1d0809f0dbe1dc42b585670886133c2b681ad1ebe1b7c34d86930dba105c3a385d10bc61f2c6f28de1109218a43f084908ee3027c044848709063d7c0d68f610ba20f4492e877118f71f3463cc84b0fb111be233846b08de110c7c54ab381260afc068474780c2105c3a343a187423d7a464c0f701a11f8e07b87e29047018405e873d10921cac03b800723e50bf617e80d08ee348d42238f2f08be1dc473a47e3878a07d21d0c09f0112018436f869b0d261b7423584170742110c90c85e31ed23c4c0d681cb0ba202f46f28de10e7a1d04314884910761f843e784910aaa1d1e1ff840507920f442468f7f1f350e8620b846b013e022403086df0d361a4c36e8f691e26072c1d081ad2432178c2e880bd1bca378439e87410c52212441d87e10f9e12442aa8404874311ac04f808900c212147b083d107424974387c5c91ed90e863e687cf109620ec3ec8741088e02f422f82b9052b39d43b88f2e813f1b841d0809f01ba037c07082470e1e3b7204fc295013e48348fe809e8e1f0b0c8f84295813e26140d6409f813e3d7a0f2c0bd243605420d0c6e30dca1b740cbc2d11c49027e1d086df013e15ac267808900c2065c0d081e5052a06b490784791e823d9c12382b70836070c0bd8451817a1cf43a0884910761cac3e7807500120ffa14ac6df074215ac04486930dc61b9436e869d059e194c32b84510b8619f471a8e2f0e1e13b49288f4123a23db49318f6083cb06840cb809f074202240308295035a11e40f2871f0f9e20ec3a080bd038602ac123c6df048d0a5604f8747052a11c436f86dd1c22031c168845788ae3d823a3c69b0d261b741588cea852b027c34d86930dba0a5420d8f6705a233aa14ac1a107421b7c04f856b099e02240308295089302f439e8741109220ec39587cf1cf20ffa14ac3a10dbe070c70882d1048f3d8c8bb8ee08343065c36f83a1013e159c2b6856b099e0224030846b082e06847d08247035a483c7978f410576197c24887e50fce20ec3dc87cf0e8e101405e819f1951091e16782948343105c23581970dbe0e8404f85670ada15ac267808900c21de40d6871f0892067c05e81a1048d1126349869b0bc61f8c2244779882e11ac030829505620b441658f2f1e26081c39b83ff07920f442468f608e6f1b743e587d3109220043f087790922090432c85c30c99065e12c81968e1f064c37081c311923b842b2c355075911467d086df0ad61a4c370869d1e5e0eb41aa84ec852b11ac36e86530cae19640cdc5c30529065e04f83a10112018422181ad08f2066c22881e50f9e20ec3a080bd0386065c2b28ee51dc20b0c77345658dbe45dc7608f62832f027c22181ad08f202240cd845100c20e840f287cf10761d0405e8197033e070c3e588490e6e1b7437084411dd239f401c809d088a2aca0f2c4790dbe15ac267806103ca0f241e8848d1efe1c3c202448d8dbe1b7422cc09508b1114637082b123e248620f2c4790dbe15ac267806107fe101c20d85d11e3d066e04f8443035a11e436f83a10ad6133c0448061082e066c12381e50ba2114478982bb1d8202f40e18eda83cb018404f83a10dbe15ac26785670ada110c0d684170336091c23c86930d36178c04481e50891114636f86dd0dc23dfc2e8809508b23c3c0198f86889311e491d8295880a45fc248424788f21b7c36e874110761f3c1ff8405079211447bf419b882e027c22181ad08f21a4c34d85e30dbe0e842b3856d0ad6133c044806107a20ffc3e587cf109220ec3f0874109221234222819b03cb067c05e82b1057a49aa0cdc6590dba1b84653862b0e71027e1d08487013e3d7c05580cf0dc249b404fc3a1090e11fc04f8f630156033c37083a108fe027c8f88f62813f0e84241809f241e14a47b0409f8742121c23f86e30dca) (ReplayFast.packedGroup 6 0x576035815c8b7f01ac0c1815c8aeb1b0c36d4529809603a490240a3811e03ac051445d8f061d821d0c7b90fb90c568fe80a4848f021c06c828f0086026a05ec0910e7d02968f380a500f602f20d6c06d06a205720cbc03307ed02f612e8e3c814b3b341d086df0dc61b940448f611e263d0405281cf017a06b4755831522ee091c33c80e708ba06b4789869b0d26178c7af81970ba2067c39c445d80f638f41318efb04020ad4032920b23e50c5618a80bd839e3c4c7a0807b1c7a02f41238f6708ba098c77d445d8dbe121c2b584cf0ace15b40738469056a01941008f5f07a2104c39b83fe817b3c4c044896d1ed211cc296807b1c7a1a2c34d86e5031e098c05e83791eba16fc9258efb1e821b9c36f86e51e5e0a9c1448b710b523db21bcc05122e902f67a0807b1c7a098c77d8201056a019437186e50dba3d8c07391f30b8602f41658c8c817b3d040738efb1e5e0a248ee86611ed902961d08f61014a14a405e43159ed214b405ec1ad1e821a6c34986e30dca19d42ed8f6d0cba1c7a052cf411dc23c4c05280bd08e23d7a05ec07b1c7a098c77d8201090e038c0e182b500ca022436e91f30e8a02f20d7c2cb0cad02f679780e303860ad40328089017a06bc07182b500ca01ec1bc8e3c835f1d0441d8775090e06ba052cee1038602247b48473062a1204052807b1c7a12047a080e300ca0ad405e874110761dd479781af06f3098c90e41af856a019436e86590c9a170c0d743159dc2070c0448f4101c6019415a8f6908e602f43a188250ffe1d0441d87750e7a21243fc852d0c4a1b8c36f86e11ec6161c38785751922377c2ae86b70df2214c42687b1106a0de41bd9159062a08fa1bcc60106f21a1c0da845d095215423a6c4090921090603282408e8f1d0c05e473f81f61cbe23f80d08e2f1b7c349869d17111c3e7b48ee10dbe1b8c36e85871ec615d46ee448f80620fda176c2ed01a1115e17780d0874301ec1328e3c852b20943a641a18cbe123a055c4990cf901ee03d8b7e813f474c395407b80f6037406f809f03423b7c05582d103d106868fe809f80f6037c7a08259052a027c03d80d501c206847b18e75035a1c5c7b085ff1e2606b436f869b0d261b742f18f5f0ba23782171c7c50f860eda14ac07b01be3d0403d80d50529068603d80df034212043a38f4085031d743e641a180f603847b1407b874201ec055898500f701ec7af419b83ea161203dc07b08ce1b7c36e847124a50296165924e80f70e8403d80ab130a01ee7af8281033601ec0d0808900c20e840528fa1244602f439f884b0fb2027c36f86dd1ec606b45b992371ec10a0614080a4833701ec0d08089074202947d092230dba0b3c7b184810cae170c7af92331ed902967af807b03420224030819b243202f43a0883b0eea0294789921503590296349819b0d36178c90c807b0342029404f808900c21b7c36e86e11e263cbc0d680930ba237848f98de503fe18a4141828723b9066e03d81a103363d7a0d0c1c3048e25b20cdc19b074247440448061017a3c4c3a0883b0eea018438781ae8337066c9258f2e833701ec7b140a587420b8c05582e300f60e847a582d109021b7432b86e1075a1a6c349834d0bbd01ee5ff83a100f602ac052407b80f6122437080a505a20eb41a683a11e8a068437082d1075a0cec0448061090e3c5c7c182b503961d5405e87531e6102967af807b89120e8404f86df0d361a4c37186e50dba01ec33c80a5241e1e542f181970e3e3c442e88b7d1bc1029624483a10dc61b9403d8679014a105c04f80610dbe3d0422b896d035a15ac2b3865f032e133c2b6819a88af01ec3978fa12486027c1d084890dc61b9433c8f41014a022403086df0dba02f439f884b0fb206b4797865f16e625bc22b472f89120e8437186e500f619e404f869b0d26178c0d68f41032f197c38f407b814a12241d086e30dca1b740cb83a10912029422f86df00f625b42b58567099e15b43bc445f8dc61b9436e8efe80f7029420b83a10112018436e845f23a202f439e8741109220ec39587cf0eea3c4c41191e100ee01ec2e1833b0012059c32b83ff0196133c0a581631d61117e171845f056a3c4a22fc0a50112018436e80bd1e5e493416591db12d50b8e1d08f40814b12241d0809f0dbe1b8c37286dd014a3e84171920f0cf23d0422f896d035a3cbc241865f1ec217fc6f3445f874202947d082e3241e3d0492184170112018405e873d10921f840d6865f0922151c24742e3814a033c370848705c625b42b28eba85c7029406786e1240e121424380c5019e032420b83a10112018436e82e323a202f439e896b1092170c39587e10c9e48e432c8491091e1cbc7c9845f01463a02397c5711ecd0b8e05282819f423cba052c41709120e8404f869b0d261b8c37280a50cf2178c14081ad0e3e197c1718f408e3f1b7c36e8de91bce18c46f142e380c23c445b585d10e350a0690c871f0f29029606784170742018436e86e1090e029405b81cb12da3c847a883a9075a0ebc19d828124b63cda140c0cf01921b743708285050207fc1439200814b121c06783a10112018437080a5075a0cec1718f211ea20ad405e875319290b8e1d0872f04d20b8c67082b91e210b8e39780cf0dc202941d6833b07520ebc24284170742022403080bd0e8220ec3e787750f96)) (q (ReplayFast.packedGroup 6 0x38c7db508b871206a27d6c6b50df13e8e105827c809f013c0424d2b8bea17c46954d258bd617bc2f38d24909f213c41e4fa1a2a644242e891469f3b45b436a4f9b819e0eaa7cbc06b09dd3e4e2c785b092673e4c48883e512653e4e1f383e11235356e2a58d5a9f1b19947c5c72510893e1e4a8915e9f0716342c88c529eff393c1ff4f7ba06a05cc80e4f6d81f203ac8194f69a14e42a42e3908a869311ac20b809f08090d061a0868106913d9e7cb809a9567011c5594f6381260b240684f618202041c80f4f5f85860eaa7aec05524093d661e6870d0e593d5606183aa83cb018c0f24f5180ba00d27a5c6c31e931bfc8d44f458d921a927a0c0c50186194a79bc2b304060a241394f3588f217142004f33a44a0b82798c11302c93cbe1c482c907493cb61c48760873f0e7c18e838a9e43121c8be4f1f8b1a16b2380c7010de9051625a8534827f051400f813e9e3718a437c4f1985920eaa78bc6190de93c4e37e86f49e231a0c2d843f98c3e19f21f7c3ef00460fe2787c3d307e13c0e8d486950b753bfe3d1832a9df7073c2c24ef5862e4652778c705060219d2774c7070b01384607b8e109dcf1c0c24c85889dcb0c241a24ee18d3e16ec2dc805d07aa0fc23c3c7b90f0d3b7e13b838e9dbb165c3084edb810610fa76bc83f0dad3b3e767832c9dab166c2cc80349d9f1a0436b42fd85d60bf2766c3970de9254678483b2927324e42a589509d971e341494ebf84ee184a75dc27707150dfe185837e9d6f082c13f4eb1811a022c3034eaf90821b5a755c47f093e0342303c58f0c0d3a1616483890759003e03287d3245647dc918800f04813a0604780eb01a139f60778e7980ae48125bec0f916f939d61e8841d1cdf100404fc09f00ed39ae07c872e9ccb018c26d8473231e054a72cc03f01be109c03b4e578b3a1842729c03f08221004727c09f00e916fe08985be9c97044c0d442a9818a030c1548e478b3a194a721c65b0b8a18ea3b3c09b0ece079a71ec15f1c730d840b24e35896a157c2994e33821e06a2649c61b192521361448203109916961df81fc8b4716942d14e2f85860c1a715c7d507fd38a607b81f49c4b0f5c1f84e11a31216026f4c57d03f9379e00d92049bc7165c2dc467180d60342337c6710cde1bd26f0c58d0b61377e06a803900e5377607b84a1094619bc2bf4ceb8caa194c670c59d0c2d190632080d0995301ac3454ca7867611ba3b3d1e90ecd328e12080170801327624382a8848b0cec1224c9585a2461a649c5970c2d32462ce85de991b1c2c0f34bff86160dea5fec32b238a1ef41d84b8982a22e168c6871496ff14e42b54b7d8afa07ea5b9c0c307512dc60a8874f0e912dae26d8152968b1fec7424ab3899204e24c2c1511e7e068a4b7c139052b0a5438a496d86760b6a4b5c3770749214635586a706e90aa61688654854b0aa437982a4909b0acc8e482729097131c09c47798e9e1de2424c377075e0e92421d26500ed20ee3e183b287af0f5c1ea86a4907301cc5a28778906f0b441d54835868620ce3d2879a8147014c05148319eaa1002417c06523e51dc6032877090531acc72c4827809a0502412c08d24c5208e15a92588e37019c38d4821838a3d62236c46d237511ce2398b84903b1b848ce4817838a48f240ac1c523c5204e235925e90230ae4767480d80f6392a405c42b232101de030807680e70184039407980c201e203ac06100e908fe032823e84e7022c13941a38112068a0d2c0890349100e03384028803019c200409b810e026a1ffc06707fd101e0338406880b019c202424380ca090a122c0650489054e031815282a3018c0a8414f80c6053a223c08d088d0276043809c84eb022c13a444b811a112a2bac6a70ae9200e0c281ac9003210c41b47f390861fca3d4c8430f511d6e421875a8fff210c40547df909a1f7a3c4c84d0f111c4641d87108edf20ec3b747fb9092489a384c8490e111f1642488208f871f143e147b78f8a1eda3d1c7c50f451e363e2878c8ff320c440e47f7906220423f5c83110191e0e42887828f73214440b44b38f7212ca3f4c7b910511f9e3dc88148fbb1ee440147d98f721f9a3e4c7b90f911f3e40088268f972004409471d904a1c723e3c8250ffd1ec641287f68ed720943b5470d90961c323cac84b0f8d1db6425876c8d0f20e4343478390661a1a2a8c7fb0aa112ce3f584b28e3b1fa425940198e3a006238cc71900311c5638a80188e231c4400c470d8e1a0062384c709003111be032846e8ef3041c03192028eeb024c8d1476181264692229c09508a502a604780a88b771aa42dd43398d560ce222ac09508a9184e36e861284a301b4128428581260a1213ec09304f909fe049827e8eab024c8b8428381260a0a1c6c6e1071914d636f85348c2f1b7430b45378dbe14da29cc6df0a7114ce36f853282c701ac0b1416580d60592042c0690109029e04780a682c301ac0b0415f80d6057a2dcc6a90b71170635485c08b7b1aa42de46158dba1852308c6dd0c210e46370839087171b841c541ab812206aa0d4c091035114ee36f853a862b110418a47538d8247023a2c06d22ad1d0e03d8e528e8301ec727473d80f6391a39cc07b1c851cde03d8e388e3f01ec719470f80f638a2371c07b1c551b6e03d8e568d170b44671460182f6079a2d1c5a30069) (ReplayFast.packedGroup 6 0xfec1458fed04fa09fc1c2863f1fbe06cc45343fb8cb2017c46391dd224a0fea931c0691c9a402420486f5202e420c20790029bcf03046f34ff380d23934720840d1c7d3fbe0348fee8e2f033403587169fdf3fcc7f784191fe1498603483150e6d497e8f591aea03700a400d86a907e922fe034900b202a106480d4315819a01a4014848d062a1cf21fdc3fb117d496e499892707c6252a92bcc8d23d9495692a908f06ca25d403489470a1a495c9289259a006103c80b5257a11e0d944ba89470a1a4954204802900360fc420e8411227d4956847836512ea01a492889470a1a402489b9253884e451a837d06f085610b48a3506fa28210bc8a14fc180d23f047e1840920e61094927906ea49b13d44374fc188123f04208841b0052006c1f890709f8301a4926840d1f824946204924f8052006c1f8524d80d23f12921c783107942ce0b884d510e9423e2b6924306ca423c859840900d248fc808524b8b2a16ea924c69f0d2a13b2921d08f0812490c924842f247e4502924c409019a03042509142a48f1c148ef52438836102420e80cd0182423c250914e8bc3471419845dd8bc21a542ee5225881248fa856c011080d423e856842d0856423c8a3512d82de4162892c6c72449438635686f6a15b0d9485690b38a26141c4aa50ada11e01a480450a584024862847c417082a104c0349016a10700a400d861f07e53fee01281aa9fcb032c1dc83aa9fb747141954fb78b1a16aa7dacfb51f6e06dc7ed4fb5837a06c47da45b3843e16ca7ebc61908a939be3cf8ec89133005c0038e6e86e3187c2dc436586e20d9444c924300d2405420b914491330d942448e5306e60dc4060806b00d2009400d886906de0dac0fe889921023f8c0b5814120c10dc61b2848906e60dc4729c06908792ff61848bfc92330f2c729490b80d240642e8900886cb490c1b2437186e221dc434850710dd17ee036806b00d23fac846816f219d0dc61b8850f0a1624621b8c9470a2a244a1b2c36f06ca032c1b183ab22590d961b2806b121642b41b7837306e201ac852841b018207f484180dd02f601ac852806d211e1b3c06680c123f242cc39985c90f96129432c85fa92170dbc1b284d506c6032c1d5912486e301ac03490151fae1354805436580d613bc065806912ba438480a837112163f9443a836507563fea7f2c0c100d2059c0f181fd1fc90dc603580691fae0dc443a81711ff60ef47f250e186de4382723c5df1c8e1782870c06b09de2574065890b21c2491c43a83650756426a923c0c100d6059c0f181fd2105438603584ef12162574060837303fa21d40f1817321c120ae35a862b1055490e066806b0ad2159c36184b509d948fe06680c109413fee0348ffaa47b15144a7523ba37a48e61d892358f862162482d1c50659226648c886903c62412444c889113148be43b92278a8a21ba912c06d244716542ef521d8e621f4420b921b87fe002403a460f8c1a183c2ec5219856a20ba38dc71b048146e60e491b8a42b0f2c20683fea41f0804906c2bd0481482e02580e9010915961668564a40703140618656a4030f4c22951fd8a5a069233dc063039a201233bc6770dd619ea4c2c1c9020e06c40b48984a3eb254436c4c7d990e152c63e51f38b023e5c8b551e7890a18241ed8454873f0e4c1cf49cf939e479c4d3813115f1479e09581351449273e4e78a85025a2f4244cc85d10de04d44314889a3ce22240988898a3cf04b409588d8a3c701ac0af802b01a1478641f88090b55477e37083930de9476e35786d2a3b31b2c35251938e0e464a8e8c3e52393163c2d551bb896a13c28d3c3e30bea16aa8d1c6ad0da546762ca85b89e1f16ec2dc805d1e1d464636584e687d70fac1f68034891f007c24740a980ae02a2670c095012633828bfc2d30cc942de3ff882c9dff3bfc407505b845a0a92821c095012214da495c3d11df1225644a90430a9e24aa821c54d112b22742a588949ceb187c37a49698c4a1be24a2c63f0ce923d62888131239523762a78543125d222e2d688738fd61e82432c58f0b59217e42f888b10ca04d4439488b825a04ac46e485f90be222c098889c91671afc8d647ef8f461fba446c945018e22341d6802b02ba0dc447a88b2928b2234015815d018e0e9447a8373116523d60c2818111e91ed63fc87b4921b11c473a48f5811e0244450c90d233922360158165128a031c4b4917f114222341d688f492031acc8d148f5805605944a2815d011e23d448681f1120240fe83581b720a124368c8905f036e410a47ac08f0122430c82d903f120206f40f890b6911b223445088f50d660c3c0a380c7011e0e9448688d3068a46441be8f3b0f4d46968d38854a33b467485b5199a3320d128d1c3450dae46663938846a2ff150c29f889c92d300ac0c0815c928b025404884b50a71240e359830f065a20cc1a24901928a14244b448d38d660c3c8dc488d91a62232474c80110a9234e469917f1205234e8d188d311d20c24015815d028e031c04780910d660db41d28901068a1e9c3d491c50f7e0cb41d981b12331468e015836902b9467682d9199837a40fa8c8c1b1036640aa8c3c1b7208945fe015837302b9084e10982150d4945d604582b3100931ee23883d1080e31ec225470980ca0804384517188ea0f442e88406a2af174420250a981b2)))) (q (q (q (ReplayFast.packedGroup 6 0x17c40588be80bf22fc250840d082601a402f92512001017e02f84a102da22fc26a87410fba0d942be8f97113e0dcc4b2850d191a150c4ad436586ca2574289837312c90d9603584ef0aa60d944af85070a1a25d23eec06b10ea13bc2a9857d0fb91d060b684d5023e01ac034819110ea13bc2a987dd0abe379c7fd87408fbb21dc1b2851311011d060348fb510b9128602f811f081201ac034874109420644927886f20060f8443544a180d222fc25090110816494480144a188120334060805f117e1d042508101018201a4012801b0ada15f47cb9015039a11dc26d8b710eb21f7444f855d0a3e06ac7ef81b7240a3eea3a0c069117e017c20480c102ce05a47f192512006102c80888e503fa15f47cb901509b61d02472c8e5247d2dc60e684db02a122fe9288983117d24b616c83b691cb07c41b388888cd7071406e866a917f01a402f88bf201210244968029003601a426488e4925b01a40358fd302da32344968de71f7124b6034806b1fa604047fd8fdd03922dc44964c8d80d6250427785530abe0d944afc9470a26255245fc069081222fc8039009083e493c7ff492d808206dc09c48bf80be01a40358fd3117e24b47f08169023e24b4034806b20120644926492d80d201ac7e9857d2016134c80448bf80d201ac7e9900909a613ec280836512e9229e2e482b501c6003c2038011002e486242dc06d101b1b1c2ef469d8812496a278c553019a01ac0348029004a1a7434986df0e1e12347d884f109b620344ad474192820f84496466b82de3234039457b8e5601ca1e0c55d0fba1d6219fc7ed09990cf61369158862b18ac7d6407b8d621b5a02fc57b00d619ac19e841d083642bc20483c1062a19ac03d9225067a104420e841b067e44342a98f97227e41e488c9083117e017c2bf816f21c50cfe0369108867b19ac036833d220a10bc883433d8cd601ac19e90a3085e429a19ec3150cd60cf4889842f22290cf61e0866b244a01ec2a98409067a05cc0b790731f02436c45f885b0afd0cf615a866b01be0f040e692250aa63e5c5ba833b067e0cf43a0842f09a621d41b9836912ca1e7446f474180f610248398f81224622fc3a086f510b7420c4c1474181961c1c1d5405f88ee017c0e684db10b61b6e06f82b50ff60794395800500e519ae91283c100d21b6c804806b1faa136c0368feb1c9a1d042a98fc7117e3e5c2049017081e1724801895f2106177437a857f0cd61bfc7e046db8782154c7e388bf1f2e102403488a72036420c6ee84190db61bd42bf86ff1c65377620488a7203601ac03487391fa6403437a84d30dfe1c0c6ee48a780d2229c7f2c41908463ffa45fc6ed117e16127e3c0691f8d0fee38386f50786161218ac069062a0fec7e3cfc31f8a10647e343fb862a0fec251c41d083641e21fdd073085e41d218ac3c1062a15ec37685530812033406088bf0b0a128218ac57b07820fec374831508120334060866f09453f061e085531f2e01ac0348e331faa405c26d8ddc9c670f04035806909a210644b289671fce3f6442b90b3107e0da41b091c511be46bc4794ddd92c617dc4b24983930644dc21791389307109492943fb88120fec80d8ff310163e042128f729017104420e841b227d0fee2a9840907f6161491f857b80d215ec405898320de401a4c1c4190836404a2bdc57b200a41ba2bdc0692336405a1fdc315019a03040c583c503fa37742c043c1a11e3f0492a83fb1306105c20e841b1fca453c20484110836443420e857b00f644fc84186f5117e032c060806d00d60f0412f90f921c64424857803d01ba05bc0e280730e561cc48ff876b03ce38cc183866d22a617449074e33872e0a8471990550366432280cc207105d3f967e0925507f6260c20d9019117e1074036806b21c644248579119102a0cec7f2912ea0331024208841b221a15ec87a9018a21b406c7ba50f588361074208807b08121bd4841913ea033106c802c41d082e453a4c1c3fb20de49541fd90050af601ec204806d00d615f480c90a3220a436c7c080dd02de451c213913721061bd487a9113102a0cec89183b9106e19d42ee91490b8e19744c150f58782097c87a803d00da441406580c100e61cac39691ff0eda4434183866d2292171c907510d84020a1c14b8225221a17a45a3c2b9168d40661fd842f084a4954802857d0af601ec20490dd22723e1480c90830dea3f948935083819a030484184a2a03301ac85381c502de03740369107019a030419d8815222a128c03590a700da441c336914d057a2dd27f7c90905b2254a2bdcfef20de15ec802d145085e452a7f7c417083a106c8a8857b229d0fee03483fb23364034034919b202e01a48cd84132025231e4278856917f062c012801b066a04ea1fdd2551f8222fc847840900d200a400d83fb118e106421188e587e23ffa463c3fb24a2229e0348717a01a103480243fb80d2402492c80690182102406684a31bce3eec014801b07e6405c38b857b24c60cd42be80691fc6035c0358fd5038a009400d83fb050e0e5c719813b1fbe059c0d98767008608bc7f443fb80da01a47f590090b921c5c2bd92630afa3f8c06b808700d63f540e283fb1fde19b42ee901904be231c47282bd08f23fa410c882e87f701b40348feb2012172437980d7010e01ac7ea81c50196009c16982b50cea) (ReplayFast.packedGroup 6 0x3f9e2c7870322de17d467882e3893202ac339900705a618940e782e30c050bae2a5854d05d629ec3818fe71d8f085476384549fcf15342a58af115d61b842208ae70b1e478457786a71e263b2c22a83d907b6410429a8ae1070612a435b86a50d8a1b045498fe7230d47862a6854b15ce1ab42a6854b14d2087c2c782eb0e06454440d860322de18942fa867309322b328e1cd41103e30928cdc2d30ced461e578829315d145760f88584903f087c3c6c3090655083e10786028b231bf43394463a49617741298676870b085c92542938b2218c43014291893219ca107c6251de1082e02a844104d2083c105838522ba0a4453e8afd14d62b7c57c821f0c0e206c40f87ff0f1a3e4c23182928523153c1c791cf16b22eec6a08d490b1e181c10f881b103e1ffc3c685ad052217d41699186a2bb0e142a5854d15de2bac220826900aa083c105854b0a9a2b9c303881b0a96153453d915190820c142a6854b14d2087c8ae84c706613f7624280d0870b1b84765845507b23c4c1c285349d971bf4763c47d090a19ca107c02f00623b2a105cfdd042a1154105820e8a630bac1c78adf0a8e2bda1c7c5490a9e34fa175c54b0a8a153457240558dc20e5c78984411d8e0e3c17580550a62473c8ed91d5072e466c56f8b030a8e2bdc8a886910d121a34354838b15f20eac2c791c310ae179c46d8afaa3370e5c2a4854f1a7e352c8a886a91a82163c8e1919a8a631b841cb8f130a9615142a68ae515d62bc45778ab922a21ab43548ae70b1e470c36b84f70a622b828e1c703107e211c40c87c30c060ec431282d30cf20a9c155849f1eb93b1e22082690dc20e5c7898ec7239e470c8edcb010a9e35228eaccb30a9e2aea8e7cd450a9e2bf28e1d1c315be151c57b870322a21aa457c858f0c0e206c3ff91a7159e471e24c8580a38715242a78d3f1a9645443548d410c0e206c420919b90ae17d417b9187815633c2763c6e1072e3c4c2a585450a9a2b945758af115de4544356868f0d121aa457386071036210436b84f709ce2b8246dc24f0bbd14c68c884e70756236a175c0c3019e0bac22a82ab0046481202ac70505f60a9c15580551d8e48121c7c6a30a620e3a8bac63121e9455e3d2834285c70b8c40f51518e063b328a6c4bd034e14d28a5c47d08a945262f386d4a28b1b1c2ec512590762162582c4f716093b161848ec49d9b1b8476645e38d82178a88ac1df03b229122f0c5e10dad3a167428ac29a6317c42f98d30a2271ecc757c6ad1d5d443602f8922a20f017c48f51058062008c0a044b7896e00d287cc7030b0143d635c86f8a193093c2ee50b38e0e16042448662a153215c8d58bfea11f3b248e38856842b0f6c1e985b88417085410585ba9b6b17ac6da8ffb9ff62152841c5eb23b541d634f869509cd41be3cf91aea0ab17c43324db58d6a18ac37b4dad9b5a36d2820c6c309cd40fe36085d89b5b18ac6d6501b8c5218c46d75015826a04c44d7501389fa144c68145e18bc220fa808c0350646402e25c86a49e271a9c78950078e06161a380c6a70e0140161f29120a003189c6d94fff909e1b5a7fdc84110ad3fce59781351b753f9e184880110353f86098813513493cfe2e48f3e91ab017c46a4adb845e170256ccadb0be22b627d8c6ad22dd3b7611785ba9d0b076c4fc4e6580be244a721c2cb0ce934ae10882c70509323608781429307141c28484f31a3125b627e8a1e92bf0b2c32949358d72473a3b3c0d70ecd235e2f3895e9173038490e460181ba18021a4c0e1069122ae0e68e64910b11e4721480b8c3a32322d2c0f70b491d0e40589828e7b072c8fe473988f2455a390c5e71a551c7e16188c881571c0c055446d81ca11b2239c06708e511a62348e848e1f037c85446e38bca3c7a278c0ef240907a637080270dba032c14280251f62484c03580690e1e1b8c083873900521b7c06684590e7a11c4930806d0e3e0ad427887430ad6133c0e480a503d21c844b683ac8f0f186c76e4755858e1d52043c8d70c42186430f87870a9e021c04588ab110a22e445247878c3e19643c389349fbf099433b4fdd8042008c765c27f019e115249fc5d10e350dfe044808b06fd24ee24382cb01a1236e34c838a91733ac410f8ecb103d1e1e46d8087011624fc45c8619043e24ec14987871d61236e310893e91af235c2a588da88a3114400180111efd226644c82429fa71a842ef4fd18b2e186c2dd4fc781be1c6a7e0c3cb08053ee607780a68e37226438d405980b2050a571c53f0a9a152c5714fb5a07e430a7b3c135138e14344ea4d2d933e266c28689ac86cb0d948c390b88d771aec35886b71c3517b62f985ed0bee3802692c5e50be617c46964d219a4e34946904de78072379a0bfc04d021a05fc09e4f3f8d5a475437b4e85879a116c2234e33875a0eac1c991948eeb08443ba4de781aa3d9c0394ddd869e3a122b3c4830a5e159a327c20904a1193632680cf0c9d323613b82a692eb3cfc0d244ff89f213fc2828d9e83ef07dc8c981f492bf1abc2c691e10da925762c685e724861b5245fc5d12419017e02f88bf00d6257420d841124a242824aec06b00d210247ea840d249e3f424add1c30ded239631f85dc913f14bc0d54877838a038c0f247dd84e21e148ba474186763cba250c0cb01820db41834365837a06c4820405fa4a2)) (q (ReplayFast.packedGroup 6 0x1b047a44d5b818a15aa6abcd5b0a7e355a6adcd5b1b2933fe1f28cfe8e53154c3944f938a2e28923fac547184916b692c85ac8b43168494544c5843e131226fc7f509bd3abe3568ffe9d473a8c75788549dff3bfc7c94227844e08c401a52a58d92093c951c59f0bbd4a862a38d4aa2930c2435c8800903b207419c47dd85661f722d8c6b30b611c0627b8ec4898b1c0426284c722914a7e181849d0ced45b6369916d10c928ce28884f71465357e2a58d5ea53b1d1c3e3855ca5370c24098832ca53346f48d9878c8f830b648ad87c107614a5e2a38d40a52b30e4512814b1b09459e8b386d68a2b145468847c18e4a1f02949c2330b793c663149262871b465478c838c8ccb0b64332529187da16f216ac2d705aa1d1a947c48308a9420e2a38d3a9f1749847c59082a51b16548a2528b8492177a944c217250f16542de52858d92177a941c61f24954a0630f85c0870b187c1c249d780a2099a1afc35f13ad3d1635485951e8949fe67885471a0d49f64938547128d347668e8982a4f714242868511140d3476285850f1a3949e66d085131a2549de6d08517145d404e18486b30685345e3578bfa9307292c5078507145921a602f886889f7345c4c1901309f5345e93c8d1724ed49e66c18d9f0a02341a68bc4f70a1a345a93bcd1d09ea371227dcd8b09f6344293ac6ad0d661abc6305273890649b2938c5df0bb20934329432186420c8c01a526f857e09fa460c1391182079a936c3d308a949ae31490e0a30f461c22a52698c623eb2933c6c9049e16542ed52639f1a215a930c62b0bd6198a91cd23921e9496e1ed85b89c0b087c2f88d2f8d5a496a691cd2f0be217dc6914d2f9c0a17d4697525b90ae3f6e8b7883f0d063f6a92cc6811dfd495631286749d9b1884766506f82560764837525384b61772928d195071a0b2413f51358612472a214c4290846106489a524d9516153c5e35243a2da1b4a1f9c05b07e548fe2cd82290b75467630f919ca46f1b1c3525149a2923e4a6b2c88b06612bbe6b28aef0a8e2c626b2c54f0a923592912c0e3214948768af8f87107a15bc8b191bca38f471c906c5470a922b9a65bd20d196e153c560520d8a8e152455c51c79abe153c58951c1a382359c2a78b1aa383151c2a48af0977f2efc5decbbd0a9e2a0a5dfc5470a9229ea542cbbf0a9e2a128c3c61f0429164630f85909f87150456f4cb3984a150461a47238e461b523fcc54119650e3e1d5838a80ab01543fc838e9f3b189416986789b27364c2a08d429daf365c2a08d4a9b2336446c7c5411a810e3e1c7805513ad0e4618e83909abb3e748e44d578a8235224ebc9d70a8214f469f4bbb9a86151c6cd49d79a7a151c6c7481b979a15045dd480f8a9a2b0a403c53f0a9635621c7c055071e1fe691b90f88f7314fc2a58d5c8b630c249048ed6871f01541afc53f0a9615146ab432f84fe0e2a135c12d13ad021e344868d0bb1015619791cf230e015419780871606110430f8af90c4229ac10f858f15be151c57b91c1159e0f8c2d88807101e1ee43d182930c061e3457d862521922a52043d1c7230e0154197861f010e1104171920d0a9e087c2c78d4b1a9209ac659835f184a0c241c791c1103633c409f8a1302560cb43d087eb0ff23e4c2d682930c06109c2078d430c4a3f0c12e85dc84d7087c2c78363184a0c243c687a10f3647145fe87f922c61e943de82d70526181c30191bd23420ecc1358633038e4862909c9cf235d471e8c3832f00aa187c375920d0a9e0b8c6a586ad043e163c8b785f519e2471c1c7520d8c4247f62a78b58a30f0cbc8aecbbb0a9e29f28a8c54b15dd0cbe197854d1d97152c575432f8a960cba40dc6eb22b91f2e3e587d2865f47f48e880550a9a187c2208ecb065e484c220861f1d960cbc573821f15e2187c573858f0c4211048a88f1310362a4c30187ff8c4a4322197c61f15ce087c2c78ae9230e206c18287ff065e16b418485e715260d8c5774ecb95ce087c220920d1d96484e3a98aee9d972b9c10f8af10d5a131c765520da30e206c3ff84cb1f2547f602a854b0c4247862a68a68a3a3152c2a68a7a9723152c5c851c38a962efa8e0c6eb238d46c62a28a969d4b16343578ea4a2f70c0c33e514990e60cc2878c549179d43b68bd867ca10b46c433e50418d864702803c4b523213f9e2ca88db8d92236a789c58f06121ae43c687a10f361fac3c184c11f253c4608088769d971b5c41f8809238a0cc419584cb1e213b1e10f8ec59d8a457a380c6d7107e20248e28f9309960cc222bc54515050e7e181845687031b1c27342eb8bea4742171c54f1a81083e2a58ae684171abc8a4405580aa0bac1078adf0a8e2bdc3818ec70416083c02a82eb15be151c57b8b0314fa29ac8e786e115f2163c10f82e3073e0e4c3808a9516021ae48b785f5159e0c0405542e380aa0bac1078a6b14fa2be410f8adf0a8e2bdc58191cf0dc2110455d82e316021a9c7898ecb08aa00cc01183d907b608dc820853507022bca171c58f0e061ab48b785f505c62b3a107c05505d60e3c3818ec700aa082c175838f0a9e352c5dd8b59239e1b842208d41043e083c6a486a71e263b2c22a803300460f641ed8237208214d469d838187020e0c35286c51e62421487884db21d9083e6a0821f0b1e1ab47f391d5073e470c3d087f9041d) (ReplayFast.packedGroup 6 0x2fe29a0c64725c1272e07780e9087907be374849b03de16224d0c6ab1396268409a8a1ea67f18742ce8612a67b087c2d6533b81be47b299cca3314454cde11786230b754b6e24392daa66b187c339532384ce020c1ba43d9896a0f62460c0df0cc24c8a16fc2df23d9137e36f86f4891b1adc26f86fa820304040e288c0814b12341e980a4a6670bac2869242a5a31674968482b8bca20aa998c09305964b826e8cdd114b613e46d8493f88f224fa997c0d500ed4cb616582849d870f8c2d54e638f521fcc1a2868509c1397e2c080f90b0906de0db8ec3037a397a0dbc1b70362398a648c65319221952995d03520ba06cc8304831840e11e44185329807a01d27e6cfcd02f605bc8494fcd9f9a05c47f851fb820e054216fd1fb05bd4c9e1e8847108014c9623e926c888311042994325806600c419283d6a6470acc1724e018226057a6f6cded1b46142470047e78b8e483c3bd87e70bf133660078401163700444fbc017105d076e2aa81db03c6077c4d041db93ee076c55e49ff963633644ff81db15952c6e9918b1b03b22932991c1e303be26ba2dec3db0a7214d493985bca607186c981532180c601941a344698cc611a49564fdb99da1c4425692c282c306040868160920b04c448245ad9fb619fc2d64fdb9fb61b5298fc0d1263b127498dc08108794c66177830304b2034432285da9d4713f475151e1872a0ce25b0d1e116b11bde35786310ded0f6e34f85350a720f6c94748e991d21bea4dccb61137214244da4b7796ca2ddc28589be96c3145c2888b60a5674adc95953178aba068c3ae87fca62b18ac2f59168a16f198c85b85aaa62716742ed531186021c14941867d0cea16ec2e084810b2e195c90182cf04ce0db4028843501094c3e25c84ec878f0e6417d8705078d20ce35c88329f8f0ad47e351a58d7246948de521f812203e490f41a181ce0682986c3cd00921c52920c0612481485623584d524291cbe07a80690e5d4c2e04982c701a1180623883d107fd15ce2b981c70c014c26089889e96d707345b553078796103426483e892bf18344af530581de11f4902802308a54c0e2cb8612a5ef4bdc3de530181be01da97fc06d0bb94bf60a18190a5f746cc76452f9a24a46f297bcf3b25e54bd609a91aea5e70c2c1be52f18a2e4b7279fc5d11e7d4bbe0c98e60a13f01b4035909f2112174484b4927926215142a38926a5db151449852eba492216a974c1690765251e310870505f619d2498c9310a96251a75dc3971d753afe30e8ebe9eff05a47bf52d18c324b42973c62315b5202e1cb880a8457188c115521780c6485a8dcc1c32371495e06e92569ecf04b47b348318ba220c445f4f7f838a4b0a3bbc7770e6201cc0038240917305bc45c8417231a205c00a80051efd4b9631f8454809b013404252e387361bd2970c0f919c54b7e4a886d4a5bb04ac8e54a9d953a153c61652db858a2322842d0850ce5213e42791a2a02f024404a8538a0131d0c8019009202d4b660ad9248a5af056c2764cc18c8e19da65ac6970d3204723fcc7f9196a152c660492f8a7e152c49752d58b8216ec2cc83f09d833b0405252bd8bae1a9293fc5530b0933de12586568b3749fc2a2854b19ed08ae2cd822b0b754a9e25492a6a3df016c0a04d15a3de029235dc6bb257932be68a84f70a1a32ba4c0c55f02891fe629f87f88e6f260439b52d385120ec2968c63f0c25402e363900aa59f1d542ee52cd8122024c8ca52cb8c3e16ea964d2030ced4b1604a92c4a3b312d48ec52c7857e0b143094dd780ba16e26e1c11302b911166e184451bad4b161e98034a25b154c463416b82d641848968fc4a58704040a8416b82d63f540ba908082d705a40b58fe2891b123405243d987b2114a93cc79f065514ae79d92090a560df28ccc2d10cad33466688b8a9dcb1ae47725009881e40228b3c10710ed20ce3c688331dc937f604684751e2134763569199237d341e08b86a499a3387c1368caa994b1b2c80547ad8f5a029260ccc191406145c6834c198a22142450349838d5a459a4adc6ad12b51b6e03286da8a2b34744c185151b3d305e60c8631182d327e6528631193d27f666889fc8a0f141c96192788a0f34e46df85071bf94b0e28685091a3d3356666853f19a911460338450a5831ea442a52bf818a07f276ec5970c3a3b7295ec6af1ba5345e36a88571a2d3fee7fd90e09a33346495e850f09ea27da68cccbf195a140c4fa49fd93fa332a668cd1909ee346428889f69463334427b851114614af64f984f9195d4aee1fb843aa56b073c2c44d65843e35926c0c5051455346665f850513e9334651085051b01283e95a8a0f0a1e13e468c49fd99a213e44fe4d0d8be245a2514c62922d12836514850d0a222832514cd0d0a3228a295cc50d0a32287a95bd2b709ee14444db52b796be14144da4d15995a140465f4d059a0a143427b8d149a0b36042808d04a56b362c51685031a21283e50784f514794ace5b28b6f09f226fa5d7c15d09d92ea65d7854117514ac62c791a69bb31ab43588dd898cb1ab43598c64a55f179c2f88bf6916b017c45a52ad8b1e180a955c5e91c2d354e24c843c888b11146a94c278a7e152c6134d2f843e34ba954c82f068133fe1f38cfe97ab152c5ea4ed78f723b5a953c6b709be1bda945d2350df1496689290f49fff))) (q (q (ReplayFast.packedGroup 6 0x289c357858d0daa20fc404895d14561b8c46b8329043648242a183cf096600624aeca131d86384450145af9d86284a25fc6ab0d52273c353899f135a34b44c984c9097e14744d4858d0d5e1b544ae883f065220242d749a180fa15cc35586a9139e1a9c4d084bf1aa638b409a89ad1a5a265435983090a3a25744d44e3b9e5216aa716cd5309921aac35489cf0d4e264c6f6cded1ecd36c63748db101a137b635586a713aa147446b89d09aa71a9c3558511026204b454549a180fa1aac0fd8c4d1bda26844e4851902ee05e45d58d530d4e1aac1ba8e2d077a38ea6f6cc4d133e14640bb8179159e39546a9ceeb010248a47b549a180fa04ac46e491587de3dda46ec54f142515ce35589a111ba1444579812b1795146e1e983f680fb0db40fd851b0ae601f448a86a907ea0f4c0b38265031e09740c38f851f2a3d4c7758f231d7a023423882b51e2124560fd8915125f3ddc2068f84922b07ec7bb851b0ae6132468186890d1e061c27647b1884a3dda3cac2bd056a3d5a28dc573125e250c48a81670e8601e439687310f2a1ec428d4d0b84020ad4120451b83f63ddc7c284c90a364c1a4e5c41b21052456354803b008e4aea2b9c9150ae5146e2a3851a922b020c425c43b139639e22b9c0830812059c0fd8e55007601e42b9872b23a63e543008f848ae7020c08f8915032210240b381fb007601e4398876b0ae606dc769803b081201e4396874b0206212a2b9d3091dd63a0c0de8fab0ae63baa48ac6890d1e24540c284ec813b47a404e485b8d521a9c355885a925f07ec72a491583f6131c65f86a71b16073c1b0888d1865237635386ab1229227649788dd11392f860418d5296172c3c29f8b0094b71ba4377867492871aa41f7491597c21a9c6c581351615223635992de83f707ec6f6888d0b361aa428685f50a263662446c1fb111a10642119296911b4c644a181fb1bda296c92686a90dd21bbc44684c91a1224542f393411a163d6c2c293491d553d6e24f84970dd21bbc966488da49a1aa434486e90dde1a3c27684e702b222349a0849f1d560fbc177867519523d6a98cc1fb1bda4d2c60c894303f637b49a58beb14b61aac9a093190992280c5d5812b159d4d0692686e90dde160487685890cfa158c4645319928607ec6f6934b17d6296c35483ef268214440bb8d091dc6179c98c8d0aa68307ec6f6934b0d4e1aac4e38a03026a34b298cd24d0d1a1a2437486ef26824c6433a534b8d5214347c94ded8d5237b420c842321054b369a092cd01a14d2632392cd85de19d295dc3ef1c7d4a5e354908387de3dca6f6c6a7098e344252dcded098e1aa43538a5a9bdb1aa42638ded0bea17dc6d34f938a3217d45124ded8d522eee68485f11a1d296e6d48dbb0be634420fdc943249a1aa435386ab03f614745f586911bda3d745dd8a5a9ebb1aa43538be89bdb493428e8beb0d221a9c7088aee9b63158c8f946918d5236c42888ded1c221a445278df78bd629426f6c5110a12291c2f38a449b631aa498f8e11189e179c7c98d98989f366c28b8a2697772eec5f985e51801313635386ab17b228b40958b00948f14242888a4697db2c040988a8a8d234c7c2f885e70d212fae355885e949314242888a4897d336a46dd85e51b612eee35486a714b604c453085e514a51a462888a588a3b4934354868d0d121a3c2ec85df09da139c12782cf090e0574446801f0062034404092ba83f71a34344851d03f609342ef41fb9286147435381fb0d22131c6d84691a49a031c1b086911776131c98f4bbb818e020c35486e90d4e1bbc3558e1105de37b433a82cf0c86099c10b8bbb0a122fac6fc8f131bed1a4635486a71876317c62885090be2313c7088c5c83f7250c28e924d17d2255c5f680c3018e020c08f86910de21ba437790831c220bbc33a82cb05a20b3c1c5826706da07ec0c88e4b1eba06da5f6c6a7098e2c024abc6a90d4e1aac4ab4be9818e493435486890d1e179c2f58bed0a122fa427684e7028e05642a98c4d1c2231549668e0c989b1aa46268309234a37d25f6c0c70d524c7c70892971b312fa635486ab17d238445f8451d92862fb428e531f8d524c7c9a3c5eb0be2368a98fc6a9238f369c2f38dae97db020c591924d0d121a3c27684e7087a0564446931f22d6471c2f88bed162e142457f4bed8aa6051c35593470a1204d45f653478d5630fc5eb8dbd259b0c248d251c78d52471a591c6890d1e139c23f843c8a3b1aa435386ab0a3a255e6d4885b97e604d4591451d92861474041924d0d1a1a24353868f09da139c21e815908fe4514446931f10b5223634886f1111914764a1924d0a3a255a926c6890d1e01ac276485b90b6420e35386ab210617946dd81351801420e35386ab1b6204d45fc495781061a2434886f10d1e13b4273843d02b211fc4ab888da59a22324abd31f0ca9216e59485e5165d147635386ab10b61474926485b8d4e1aac42d8957026a0db45d3495786da2b2242dc6a706da332a28ec9430d1e1a24041843d09021a34273885b02ce102435383af16fa131c580851d12ae04cc3d880d122d61cc40698d9f00e6077c71649438d4e250c2638d8a9287131c3548d850be217d46c48d031286250470890831b05384637486ef1c214d1696d86729c2312640558e111dcd4d0e2888a3494b71a9c3558a5b0262) (ReplayFast.packedGroup 6 0x40bc20b8349102615c426780150e621dac41080b7057640ac81d85d50bae230c80e816f09b6053c81b833b106e15a41d7856d03d5230e1aa8165022a341a410c06110421fec80e81c3203e40ac1aa8f309173230c03b40f381f640cc71c902f01ee40840798fb302de0714045806101f640cc06980c5082e22e426d9329099e40dc39587350ff61f6415d902b2076327432c8e690ad14a5e1dd88369093059c0b7815d20390b7e159828905be21241385141899e136c94b45bf839a072c0e3901d203e40842df91411f6532961668e5d1cb600bc08c93490d4a32943638250a69300bc16685d5069a09429a0d1d3069a1d1481785c30f021012995c17b23f12dfe3068b7ea633095481153138bfa0a12988c26320454c2600a801702a23ea412040138fa21f4c8c691f702a2004c1204f5180d203cc0684155830a0552221c2b5057240a4221902682ab05548198e3988d640ba0aac15902aa3d4407a8e389ea301ac0b3833b206a061c7d98351204a40bc05980bb08ce106c2388479206240ec04a80d10596409c103823f118647e21ebc3d71ea14c1e1a8901ca5ef100496fc5c920714506914902901ce00f403b872b23a63d5481d8487090a40dc81891410c014b360788f6d1f6648a401e8570a55f00f4486529782ca407231ec4770c7a40da93dc4d52069478e8a090368ae3038403b4183912a03c4034818307a240c48f18571090a49ec2e49025059e034293dc0f1245201a4235840509a240dc64a902a8307060c8f1d03b03424a2a0c1c0f1245211ac2b8840107fe172426784d509a2409480e9037059e060c24391e28ae3225407880690fa647dc93d922b0fca48a42358487206e15c4248928b84ca40a2248c0e70cc2124293dc0d105620b2c1679027204a081c2e48240a49b068481c5229882640d23e5c28905c117e62e2902d1a5a103c79a87cb0bf1486e2e285ff18f645062689034a033022c80c4885a04e3cbc80f45558f8a15523f0c017117d1f1607382bd082e24fa3c7d32520591cbe03480f5112a325231ec47108d640c481980950e5d15561318fb28343171420a865f01ce11ac2aa8401245606822aac65f01ce1054235855503431f940d04555802e002432f82b701ce155417082870b8a105423585cf0e2601dc1208fb3204a095c8118289204e1dd42fe88850f8a1f840d045558b8a105415b865f01ce11ac3c9878f0f3248ac3e287d91e6a1014442863d09220f241e885550bfa40c494790369eab40a415b80e7082e24fc81282552052105c32f846b01ce408c01e80770e6a1f640d0c1a10a8e1242727d035083240e26eec18710633ecc3c0c41b20690e961688fd323310e1e23c91e720750aa61549021030a40ac1de8f5524510aa60e181c7203e40dc8158dc31e62059c0c384cf1f6640d4817841b055248ac2e7921a855337748138dc30f021e4c1549025059a095412c836d204640a41d2820305120ddc13842a99e623774813902f1b86061c7d990350836133c0b384e309ca02440358e5d1cb620c481d82d1192a20dc1d683af07760e1c81486a505ca1964154483190621ce40048e4ea0af22fc8174c198ba20f2c23c84068a2b1454511cc1924f614642898a22974f144428b8d9890e3188417b887096ef267c29f89a2966b05cc0bc817b20ad0b7606e82dc94c7332c5648135174d26e64dc8b76936309ac5174991932226c4535813114c526c6095812d166926464da8991026a26c2753cf051d4e3bf48a08e88a48711ac2bc8413092147ae7d791ab9f0a1744791514189aa01f20a1c05302853e2602b851b8d52146a793c05b0285065e3548021032d3c5678a85c70b923e2278acf270b8a3c52841c63f26252a1e4d48afb02622a1a135d01504d62a327e9c6a10c1638ca2f1c59d0bc5013607a804c95a33f4c579850f15a13f4e28184f9159d2d4e0ec925894cf2d4c2a68a6699e7152c6794421884245027b3cf0f07dd3d6e02f89119cca152c4884f298a9a153c6a14e399c720642788d15f235645621b2c36526553bd6119928292570bdc33a46998d321a842ec419988e224aa0cac19503323be2716c61f262137b612e85de9aa71a647e94d2da04616a48164d178366079a640c09301220e5477a428188e60a0439e4c4d8192031c32987530cad2fc60d4853897df490c8e44beb85860342555caab0a8614fc5544aab955615346404b9f8a8e153c55649c18126025464949a184ee0e5c405895d855a03b49024871873608b4153486da5160eca186c30d024a0cb2385d2f707651b8e1f391c88ae727044ed81351329147637486ef0cf913262f38a58897f105c7c244b3a55e2fbc2f58bf086533bbc2ed42438402090a0fdc6b323d61e320f6c0750e1607b2099c2d125c101f603e8beb03f61a24355868f111215cc4d0813302ee354c62685190a2e0ca40958acf15ee14747088afb16062bfc3158ffb0aa6139a194cc4d0d562eac28e835d1a2e25445cf413380fa15cc35586a9139e07ec35384bf026627242648dec826701f40fd8573097e04d40998549144504ce03e81fb0ae612fc4d08329026a1474501824f10e221b4626812502660cec35586a9139e16b410d85c30d521a249518f2304861dcc38683df1eee0fd402b81c11d050ca603e81fb0ae612fc09a887110da313409281330d56222435489cf17d6)) (q (ReplayFast.packedGroup 6 0x40643ea81cb119240dc1e884832061075e0ab82a9204e119c062902b029e4094089901f016e00ac654847f205e40ec81b85d1039640620abd02b029e4094089901f022e03843b09033207611fc23e902f206e14ec81885d10a5a075c7d980df01ba40a4810903509a2106c5aa8dc11a36055c24985a483af407c070903308fa40c423f90370a5a40ec2ee81832042038c814902501c240cc81785d1161a07740eb82611bb62904811849304990aa6233902b016e0be41a782a885f3119c0a7902500ca044c80f8089016e1d1c4029231248a3c348fb922b07420be481d882108fa40bc81985d10fc22326233922908012086089901f011202dc233814f204a01943a38f0d248a0e8417c903b246248ac818902f0ba20f44727840085f3119c07f802f090e12148179037206214b439e83d105f11d7e2fe875e8f9b20843e690369043397472d902f08d640cc41084712061208632a849f23ce1a9427285688f9b11dc8174761804a00ac06980e101a2120481945d593ee101a0a7c351029d054e23c85551f66105c91685c52071053e8178e5b1cba045c08a802f04a2110c81d85c30226407c05b814f04ba3ecc2ea8153039640dc241847f206240cc3b08f548bab11e407f802f01c240cc23e847f206240dc81c83d10a5a1074200921b0f9a409c3ae8c790e7a0be622583772625054e72d8e5d088609747d9903b08f2170c0448152829f396c72e8117022a00bc12884432076009401580d1029e3ecc2aa80f52065053e015802501a2034c72d8e5d022e04540178251088640ec23c85c30226407c04480b7029e054e3c0922c829f00ac01280d1038640847b688c91ea902de0178e5d1cb60ac417c85d52076208412880b7203a045408b8442816f00ac1588025029e175481d802f05f22084128864901a240e42e1902f017602dc07f8b7f02a609747d9841d231e052c0b7840520421f5412a8735259a408a8c7d27b02a1054e93d815296ff00ac1588025029e175481d802f05f22084128864901a240e42e1902f017602c43ac918d0faa1cc4461841524f61012461d0331eda03d48108fb302de10748fc482191860be23b0d02f04a2094c2e1925320463ecc95790388bab175417c414f85f2053c81d85d5856e20822b2c73d20610bf62ea8152829f0be415880ff005e0bf42408487090a40cc817903720621594128833b2452053c80e84db16d617568c78600829f00bc17c82b10aca053c128456585fa40bc242903107a2121c81b848120660be405d80ff0062007c012802b1cba396c2e19039082a10043e6875d0aca0ddc190873d0886046c80f456585fa170c2429031090e40dc81782f9056203fc81583ad0aca0cec455901c85fb0be41588025005600bc06882fd050a409c15990290baa005498c45d58606194217ec02b0562009417c8031003e397472d832105fa195c221c5d525790bf60188377056203fc08b84bd023612e480e8459203e40c432b85c3205e0a042b5903685f30ac4012802b005e409415e82b5057240ec814902708860be413f82fd0ca50be681282b9204e40ac17c8389006200ac012801f0642110c15e903b005e397472d860b0ec240dc3b184b92022139408e476396fe12f42b54761a04a0ae481382bd2076183481885fd20560be41c4901f06ee02ec07f852d0e7a1d8c1d0875f88960f4481742f9a04a0ad4814802b0562110c815802501a20ae4813802f0ec20be452b4443a04a0ad4814902b056247c415e903b090a40c481783d1090e40dc012844320660ae4813902b017603fc1bb8389203e1cf43af922b24524bda221c2bd207612042215243816e0aa48f1c34f2055465e23c902e9cd300f432dc253204509368128201205e22fc3bd87d51cd2478c0b3824d206640d40709025205e080445f877b0fb2060c81092430cb640e2734c4790ba2393c2024ce3858a338a5aac6250bb91cbe3bd91ff0faa1cac200800900f1093681a847f205e40e420c8265049a1cbc815424da07240bc81d85c5205201a407a889501a20ac4734930b04ae093481382a520460a245aa4e69a07240bc81d85c508f2060c810902901c640942ee8cd9141607140c3901c81cb060c07290209a0f10ac81a40e582e240d2070c0e101ca341a109c213050938e67bd8fb29a5b038c06f8d07a042060c7d948c3869a40aa44cc4db0809208612c902881e70acc814801501e5193e20e80bb01620ac4036889507a220842e1874504a2193c813802f20460acc01e902900ee1cac8e983ff099e059480e84db01e6325481b48218162243401e9318902710742e488988ce303dc33845f9a05a0f2c2fc455584b64934814418384ba40d42aa81832066225403492e10fcf0b448154183830640e22aac555031e40d481c83792066060e0c1902e8aab40e4812903b205a1f9c81a842304c615523f3d0390cba4a2a2aad0231a5a1f9a073c65f01ce0ac416682c9204a409c2aa9023168e465c3e5476d858640aa1a4c84903d5053e1aa902a802b40bc81c80d3018a030c05f80151f6603d40788f5120664084814866105660a2417087990fb2490c81a40158406085c81790390b86034c062803d083a01dc486872b0e5a40c43be80150eda40a41448f37044a17f49368d2c802b03ec8198e3901ee408407d903301a603143a791d3007a170c0458e5d1cb6) (ReplayFast.packedGroup 6 0x9648148d2d04ba09541728fb3204600f403b873504ea49043ea85c321590b9612e8830833f0c84810819f205240bc18f903b0ba2045480e80b7069e0374172434f839a136c0074321833e40a43b6819f205203dc817831f2076174408a901d039a136c0a9901f016e009419080e12066487c8159031077611cc0fa816700250c86817831f2076174408a901d039a136c05b800e863f067c8148115203a073481784db016e03fc1628761034a079418f8167204240ac1df8e28834b054c80f8031005e022c0469027034a40c218fc19f20520b143b08115203a073481784db016e03fc0f2816f05cb09947d9419f822a40740e6902f09b6067c7d981832042229c81c42818ba2003a0cfcd2d022a40740e6902f09b6054c80f80b7006200bc00785d12076067c045808d204e40c416581a5890a183414281a708b1067e08a901d016e073481784db01fe3dec0f2400f801e2c6c2034153a05e045480e8063016e02240e48153204a067c814831f1a5a170c0d2903709b611dc92287d50ba906960cf831f02a604540c98cb5205e06942389031070e177a0d2d02b0056067c8148281004a34b41a780d1022a40740e480890326018c05b80ff0062007c8c5875d07120cec1d683770642069408e851f05c90e260448153204a045480e81c9033e40a4696831f0b8602dc3b8419f833e40ec08a901d0392022481780b701fe009401582c50ec20d3c0688f5101ee03ec7d99021206605bc235921706764a5c815434f833e40ec08a901d039202248178063016e119c242848709024914818903720661f541a7431f833e40ec08a901d039202248178063016e40a46968389248a1f5418f8485090e1204818903720660d3e1e884db24520ffa18fc31f20560cec14081930062007c012802b069e045480e8e5b1cba064c65a819f207640a4140831f067640ac1d09037005600940688d2d039202dc04480630712462c3ae80ff24060eb430683770ac90e86015802501a200c400f802f240620dc1d283ad07720c84808876323290e2618f902b06760a040cf903b032640bc018801f004a00ac233847101a240c4901860d069f0eb41908e32863f40a41408153204a40bc08a901d004a00ac18f846708d618f40688f6d1f662054810431fa05234b4223428183ba067e0a99025022a40740e4902f016e174423c819f069e40aa0cfd02f02a640942e88115203a03fc012802b063e067c06980e11a5a0344819902908fe11f4815903720620eec4b58280833f40bc23c8153204a174408a901d0392022403180b7100a49148fb87d507120e84814819f117e3ecc00b8007080e052c75043a1822a40740a99025205e11e40e480b70112018c40291f70ba2097c9079022871340bc23c8115203a072405b808902a640942e88770863f40bc23c8153204a174408a901d0392022405b833b0ee240bc08a901d01fe009401580d301c20344819847f08fa40dc455903082a740bc08a901d01fe0094015802f02a60c7c06980e11a5a40cc81482c11dde338c39f825108fa40ec81b833b206240e42e288aa863f064c0a9831f022a40740e48089205e02dc1c4903b04ba40e47d985c524650e260448115203a072405b819302a60c7c81780ff005e0b3c128833b07410c7e8178115004a00ac017846708f211dc81d9037059e0944068831f023a12f4172c4b91ab5054e0c981150712054c819819320560b342418115203a072481780ff004a00ac24092e12072034481088c301ea1cac7d9874f02de463a0a9c24f04b240a40c9902b059a120c08a901d039202248178063016e11ac0a9880520761e5c81c866105ca0ebc41b4483822a1d841c44447a05e045480e8089039203fc05b83a1a4f60b6a1c4ccb50d32176434f811c86b30eec1d5434f85860b2481490271a5a406217cc25d20490aa61c4902684eb02dc3a2902701164902072c0e5203908fe9808007047d03960728e38840f096481241579ef647e208ac11502ae07763f3903a82af04540ab876d2051055e08a8157204a075e166902a833f34b42e890a52621055e8cb80651a5a055c08a8113203e022405b880523ee40ac1649027040e415a0abc1150186044c80f80b7004a00ac05781cb038640dc810902b192a060c166903b1f664094817814f8f0224fa08ad02f022a40ec015802502ae0344069814f204a044c80f80b70ba211e40cf9021038607720cfc0d303063db408bd229127e3eca08ac02b004a055c06880d32056053c81280650226407c0448117022a02dc72e8e5b05f217f41a790310552075c3e686a50c163f4c813833b040e11bc3b987131c2a31e49188275033e1d7a0ebc1570552195432c8e5b1cba044c08a811720560be41a790310056009406880d3203e02dc07f835903ae0eb41d58377075e0bc481482e50f221d7439e903709ca1d8a154ce5b1cba044c08a811720560be41a790310b860aa4817434f8c1218340eb86a485f3055c81580312332170c81782a908aa40c2154c02b004a055c06880d3029e4094089901f016e11c40ee81c32042060c7b692290e363eca0eece4f19b1075e1ac8e3282af40bc0eb9033029e40940ab82a9204e119c0328113203e022405b80ff03ba40ec2438485206e40c40e5852d07a21d1c9228f0d0742068c2a7844683bb081c2338113203e02dc45f85d10ef6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bac2b4414f81ea3ecc00980bd204a0ad4696814e8293407400980bd204a0ad407a8fb31a5a01840a4903b0ba211e41408939105e1dc43fd8007029615ea0a4d01d023240cc00980bd204a0ad407a8fb31a5a40e42e4841d12723f1c4128823206240dc05b8149204e2d1c8ff872b02ad0526998860d00524a3a08cc013017a409415a80f51f6634b420b846b25be1c6a05ec01305a603d47d980bd059e40ec08c90331eaa40ba08cc0bd058e409c167903b002634b407a8fb32072197412a9023109a045c2fe85ff0f2640c42e793251cb240b205ec06d023240cc9109031205e0464819806d017a40dc23f889501a102f608c903300da40e423880131a5a03d47d9889501a2120481d85c5056e02f4412411980da004c07a8fb32072225421680d1023240bc0d0903b02a6121c2428251206e40c419d8149260e136c17e8601000a1f5439a8078823340e481785c308ce03d47d9842d0026198469681a12076121c2428649206e40c492e87d324561f543cb87e50e6a124423691f90ada40840b381fd075e23041739027050e1dd208bc2b30f9502f692181cd2039004e009902880f3105c2b84013a072081c00985c9205d004e07a8fb300f240bc20e806d204a01ac00980bd0676097c8118243007a22e205ec0792056032c1ac4079840e02f481d889501ea3ecc15e807901a20464817847901c101e615e80f51f66033c2338079205e038620e871a80f303d47d980110026045c03c87d302ce47dc122815c817b225407a8fb3017a0b1481980d101c210b42338485205e40c492e87d30faa47dc39a890d007a408c129902501ea3ecc008881323f240ac19d884907560efc8104183856e48c207ad28b030640cc07a889500d2067c81d84810fce03420cfd02f030640cc81c865d04c6408c2fc8379086a0974126418385f240e40c1902f056a11ac20a85c909221f9491587131945060e0c190210af240d20a9c2d3207612148188487206e48a41e8808d00ce038423380110412084481190270566054c918922b07fe450426d930682a716fc0a4c1cd260d046e395877d2056030c12a902301a60d34128874503fe0b7c81340b3807a034c03b40b18022133c26a901d06aa0592057d08b203d01e606e9021030a2254696902901c240cc0378119205e1074069806b19c640ec2e2873f01ba4084338801102be057408d92bf0d96139c8b5869f0bb2282a009d02f203a49ec7bd901d112a34b481480e1206601bc08c902f083a02cc05780b100f240dc39f806d204a17249848013080101e67bd901d00de0464817841d016601e408b889900da17248124079883a1f443ea918d0e6a2dc40028078823734b481480dd078a408208ccfb31a5a40a40598011058a0b0415f903b204a409c2e38b470ef61f54817841d0e721cbc267816702be3dea08bc0d301c240cc44a8d2d2052338c81d80d1205e11f407383d12061045630e82ae81cf107479a40bd81f6338a05bd0211f6605bc05980b9017602dc03680bd204a40a4815929706762dd205bc895016e0b1439f40bd8fce05bc05980b9002201b4812902f102a11c402f833b205640c48fc88370e620ebc44f83ad0ed63d8480f8377069215b407340b7a05240ac8108fb3017a40943f38115022e159c05b41178fce3d8480f80e706ee481a08ad0211f6605bc0a3846722d63aac81a8191193a175c81784a308e21354502903107b213b205ec7e702de02cc05c80bb0022205419d902b106e0eb41d78377017a3d8480f80e70ada3aac1a48c9d0ed6170c3bb40e78172119c2b48c5b099e147c4ba8816817b004444f80b7a06211c48174011806240bc0a9901f0022119c23b8471023640da008c153203e045480e80b701fe00940158011206e0c8407381172076069424380d1023240cc7b680bd01ea40848148fb302de21da08cc0e7002240dc0cf8321023240948178115203a02dc0a49021038a003e96f800e8293039c08b903b034a004481b819f06420464812902f022a407403180b7004a00ac0c192db24523ecc814844903ae1f4c3ea91f70e6a08fc0a491f883af40bc91481172076004481b8321090e054c80f80310c02046e1729030822f039c0089037004a054c80f811b205202f4819902f023240942e8819f0642045480e80b7001e07148108183022d046e8178119204a1744008903701ce067c1908115203a02dc012802b001e071481081831cd63ecc3e2903281cf0c8408c9025205e046c3f3903b0ba240ac16182c92052409c0738b4720661dec3ea9171183240c48b9902c823707740a9901f002240dc29790310a3e0c8408c9025205e174463d902b0bfe0b24813411983ae004481b8153203e046c08c8115203a02dc07f8025005600bc72e8e5b033e0c8413a903b08860694243825101a20cec16d81c5204240ac6528d5b0ad2069c0f983a884eb09d418f8fb3205e09647aa4321a05e045493d901c863f155481742e58a5e114a13ac011206e067c8178115203a009401590331cd611fc81080d1038a03d47d9816f24f6004481b8153203e40bc08a901d016e03fc0f28451011a1044818902d0a5e45ca0cfc0250056034c07080d108fe40ca008c275205e03fc08a901d16d61d643ea819f204a073426d80b704b20b9481483ff1a5a004416d4275833e409408a901d039a40bc26d80b70676) (ReplayFast.packedGroup 6 0xae615c85050a22340a15cca0309ee2812154d3450cf90a061b0835b027d0436276810d175d09d60a58346849b08e48d04245859a0942121d1b7068509063159262847f0c3c904420d8b1619fc4b48612841346fc75788470ade20ea103c517237d07fe35681ff0df63abc42c8577107507ae8d2885310b2471479d87c303d63b220ffc5530ade05140c9870a83d70ecc4c2837c83bb34242888a0883af17cc2f88d38835f07140f341ad825604c455d41a58dfa24aa0d1c05b220a0fd20d0c021005e04f20cfca87033e04b409a89d0833f289c0958bd2814f03ac05341998e0e477a04fc09f0c01023604681988307044425b41658c0a1ed41bd415f835e46641c5415d80a613c20abc703029105562429200801300242f681550bea17bc6ff41558bda382c2d385ed2555054e30e8277072e0ab20a7c1d91119052636e8f1682371e348d990f482331c1431082fb0cf9045e321864081fb1bcc19c40fb8b2a4a4207bc1d923e903d62cf85d881e703cc0968131151103ce57f812b17ad03960728af502562f32072c12d02622a0205ec4ff017a144428b8d8281c3025403682cf1fb9034e5238c4e817b13fc6e284ff0a16362a05dc0bb149628b42798a3c81774ce4284896c81730e4c0d440b78bca163485b40b585724062059c30925b902c635592e2815f1894981408b81c6477203cc34509a646f2039d1591cc209cc22e81a2807f0c3c0a585051a3900de8df884713061f0c312919b0761005e30e933f054e18948bf40158612241441f91608027187413b86168023188c117924a801f038c0c140099a421c846928d34800f193432a84850c2d000e815800f204a0964008833b001e4094004901d01ea3ecc003902102de000c05d801301a640a407e82b7056640ec813902f20721d1432785c30bae40c448c860f0f1d0046004901d01ea3ecc003902102de000c00980d30022005481482b3204e40ac8179039083a47e4845872b0ef2407a00ac00f204a000c004901d0026005481380f30cb50056815800f204a002480e80f51f66001c810816f0026034c008908b203e39a441c400f800640ac15e903b056a40a494b80032072002480e80f51f66001c810816f0026034c007902323da1cac8ff80bb0676204c817400f80060ad412f9028800f000c00980f7205240ac1599027056a409405d80f51f6640bc003872b268202c481a4007802603dc814902f00060ad481292cd2631000e001902f0012407400980f508d611e423b90331eda40ec05b9036800b0c5c8f04003802a002480e8005017a001405c87330f2e1cac8e9877d001240740e4901f2056000c8128007001e40a400980111eda00dc1a98357205e005c811803f2116409a01fc01301a63cdc08b85fd0cb2197c7a0903a802f004c7b68009203a030405f80111cba396c00b902d242a40d201bc013000a02e4395877d001240740e4901f2056000c8128007001e40a406980c301ea3ecc008908b204e4c6410182de800b40ac0019025000e003c8148009203a004c06980f51f6601847508037000a00fc01e9217205a408c19d8078800f00440458089015e409a001c00901ea3ecc7bd902b0012407400980d301ea3ecc05983af00061cc41de876b2042071416e854903d5000e00980d301ea3ecc03980b90006001a059c0b3205240ac004901d0026030c07a8fb3016a001c0e481c5203e40847b680b90e5647fc81787c5207620dc19d83a908de0aa205cc013001240740e290211eda034c07a8fb31a0e47e2003c0b32052002480e801301a603d47d980610ff648c475086db0e561c4c00391f904820ff481740b58012407400980d301ea3ecc0458089016a409c80f874116e902ce8158009203a004c06980f51f6603dc81081c516ea0cec1dd800f01160224442400f8012407400980f72042071407d903301a603d47d980610ff61cac00740798412004c06180c101ea3ecc00882510b864b14818902f104a40e200bc20907ad005607280098012081c817801523a6004c00480fb2066038426780f51f66105c23592df080900563958013001203dc81080fb2066034c07a8fb3001f40d4215932a801340bc8148015204a0ad407084cf00121cac8e991ff1c9e4b7c12080170805002607a8fb30026034c008800902ba059c6ee91f8801303d47d99029002a409407084cf0026034c06080bf0022397472d833b0d96002481b84e3206a106c059807723f2408c01f80b9041a0f5c8164009856a03d47d9801308ee003c0e390211eda48a403c823f001238ac3bd400f8026034c0074015802206b481781670026034c07a8fb3002a1cac3c091f8802b03840b39029099e004c06980f51f6600448e988031bba095407e8601204640c48f6811b0b8610147e08479205a40ec99280150c1a409a070c01123c60592009c013205d02f60e29020817300440b3834b02b9004e00880130172038408c84cf02be05540b24013817a409496f8013056a03d47d98d2d0f021c6a08cc0e100d6052423881192061052600980bd204a0ad4696800e8233046481980f51f6648843c08013017a409415a80f51f6634b449f903b20720b2c2e49027168e1dec8ff87d50e56100c004930081c304648198013017a409415a80f51f6634b480e81490b86053c81d9039090222540708477206e02dc2be902b192a)) (q (ReplayFast.packedGroup 6 0x41448918e7d0822447a06bc1c3036203740f34097808215f404681670ada133c06b8125024246341ab8096824b15b4046857d0082035c081808902ce07ac267839707321da43b28ced06ae04940ac8187074e3fe2092cfd5207a4c141518e7d2156421c85083cd008a1c2412e908c824315b4046857d0082035c0b38121012f04940e181b103ce038c04b8187207a0a8484941259fc6061c84041218206047c020857d011202340b3856d03d60e5c1cc806303920484092930505460a8473e8361074e13a409390df219a4c3486c412783ce038c887412583260e5c1cc904506ca079c071904f1f224142090c1c9023e064c0b3856d024241141b281e701c6413c14b829f209a080c8234121823e051c0c881c902ce15b41cb8399053a0a8c150836104ba0e9c2748121219a065487541218406080487d40d782ce07ac267812106ae33b48c6876901ae04940c68fbb053a0a8c7f682031fd10496001829d05464194101906281af035c09081c9020e018c0448167024e06348308125032b038c0f341279f764c141518e7d201e3fa49869002824b02240c98365260a0a8c73e907720c64c3483840d7812e063400182a120cd025e7dd82a11fe1010604681670ada133c14380970366070c06b87670ed2010401c8ced06ae04860908181031a3f52090d059030e3f1204bc57d099e15b404b40eba33e3c9a04bc0970326059c07583572102061c0c08fe306ca379a075c0970326059c3a880eb23d20634132826306ca435412390cc81d733b48c687690e62035c6ef8fe2811b11b40f5839b072e1bb4143813f08c6158c8f280eb00d6023482e90730112019c090858906ca4184982829d05460a8473e81c320ee4194831906720e211c41e882b30406012407181950fb904861cb91e500d60e64090408d872e47941cd813f073211740fb819d218a0234090c77f1d020ea47da408d80ce0e5c1cd845d03ee067442f91e5027e0e64376858906ca4c1414e82a3054203bc06882b12172431c85f90bd2176038c0228203024a0744090808c824b019c09289c51392074c093808c824b019c09a812513ea074c04641f781ca288409a89cc81d70e5c0f591e5073604fc23684cf07321bb437980eb074e2dcc1d48a5705860cec0fa82b105a216241b293050c2a07dc22e84ff033a06c40728a4321a643942ff90de83ef418482e905920ce41ec83b80890386041c071847505b503ae1cb81eb08c647941cd813f08da1bc437386ed0de613c42c481f701d63ed222ec4e308ba270a278c39703d647941cd813f22ee13c227fd0b920fa431c85f90cb02d237f2278d06b218613a60d890d689c704ac0968b9c8923150c5f3446d83d60e6c248839703d60e6c2718b7708da3d2c58544e389c62c42272cadd0bea2c920cdce5f0335138e29f8b0289b7073c93f446d95561ab436b883f238a3b242368eaf0a46039225bc5431b2d12761d987bd0f7e47144208ece892b07644a84491950214fc53e44839f862bd2231c6f10dce1bb43798e5f03ee161222ccccb0a9a2b22229cb030a962bc2104c54d17b507fe0ff8bed025a04ac5ec41ff945a26b409a89d483d70e5c0f589811c96157c27741eb88b20e641cb839b03d64704104854915de151455481ff157508262a48a8b0412142453e41eb87362ef41cb849d09061b2c1cc84590d8e47040f5854d16322b0458a8a97262a118c58b8453098e3b220f5c4830d960e6422c86c70d2a147c2678cc31b3e366c61b81eb0aa6051499b81931b32179c4144483a382120c2488399196d1246248839b177d12461cb84910a921252248c4b5092214d42a984b7239a0c2c2518eaf10a621648e287c3065a0ecc26381b115ed12de1cb849d973e31da248c1930922154c24191c107320e5c1cd849d0a9215342a784b707362f3a25bc4a318ed127624e8a83155a128e8e68f4f25e512762a38ab90a8a29f424ac54703fe2a9a248c3971c9646ea241c45915dd08265458a8d0a92082453b4459872e14c436184b51302157c22c44578a9a115a23cd0f114f911de2a68a2688e737ec2858dba88df1ad4318886c88db444c979446b88f60d620f5cda103d630da233c951237d118e35c8eaf0dae154c41f81451e764bba22ec45d155204c44cb445d826a04ac4f741eb861e07ac8de44599c9613aa229c6b90dda1bcc3cd91c522c61ef437c83b10c4a0b4c33a4451896a051472584e888934bec8e6444783620eca215c54d1549106e1179280882f36ac203c54d16491016641854d155d100e730837b06ae3ea45a344018d661ab462340d78386035a103c1e3040d03d636380f487ff4c7c7ae43f580724cba1e0c6c725450ef6242895e870f1b3c1c343ad8c36378a1d2c0f903d2225434543a18c8a4b921c5c0df12190e2636f91d8870f1ab435d437d8572283a1bbc50914650d661e092c281af035c68b4357839247ea026c18d00990d5606c8f3301350d4e24a861f0c8a118a103c3b31e12081a1a7c7a906850d263548e74868f127421e4321861e22ca18fcf8d0da90bf6243865285f718ac8b442f98c564962173cbd517850b96122874507150b7e6f5819d16650b7616e8e170c62387216ec6290c56384a166ce1b1c42189c70f42a5855e0a941cb932c859336342888a3e8583185c30882bf8596195205bc62b016d0ae615c85012571) (ReplayFast.packedGroup 6 0x14144a0445d91de152c476445b8a9a22c2224c06d0c4a18ac314891d0bc6247a215c9330d3a244a210d095222e135488d4403819a032c03686c11c8d02c631080b0880301b47d043f580d2142421e849912610f36484854b120d0ea60a5883285370a6c331437f9a560a9a1b2cd231c0e34c470e4091812203421afc40f08410d5e89f91470816453a16fc6b1080102f631080aa817702f405d42db8dd61622168c4bd097600d2166d0e721ba174486840d781ae13aa04bc597012e0b02009c013090a3afa15ac49f0cf10ac62a68dba854701dc1fa803b00050a8627b8d80823b069c25e811c853f024c49d429d99f6350c1f28d688537116c3014297a2be459487a426b8a9e152c567424399f2153c56a420980a20fda101c14b14fd07de2a58a68832b06548ed41eb81e626ac09a89d283a3153c6a541b18a9e34ea0cac54d22a1062e0c5819513d213dc4ee419589f21444622418b93b630cc2828c408303386c71085e51c1d05465c08b870bca2de2092c28b1021048616e82cc823f449418a410389a2134c84b40ff8bd2163476140898dda1bcc04440e584860eca044c2f7045e3f4433a86ed0de608bc56d83f90456080a03ac7af1cc1010602081eb06bd018629e89a2808307ac267839b072e0e642b6804101fe04947a5807500c202240908151023e0a7c79d8e6101ca040c2638af482070a7c79d8e61020647143c68045061e131c0c0852325f1060637681cf02ee161409c85530e9246943a78f7e823f048408f84c71605047e26786ed023e054435983a704d604d40ca87a70f7a20fc1d9819d20260ec436a91e5039e234411c82d30b12228410b93231cfa344c21190c082a305441048a8c82a315b414f8f3b1cc203942638a7c81cb0c3c35991b9033a06c4072886d25f211ac46941218dda133c0c081211b7e04d4599412183fe059c090870b25f207442918b0e82430c3c2b681cf0b0a154c8de923b234a214c07181c51efe3cec6768e610ed207440f3408980ea03fc030830f00823d2c0f584cf073602240c0832d0f3647148b187a511961ef48ac8e6106fe0b7c35c8e6f0df246f477283b108f60aec0b89166811301d407f806103d61bb40208f4b03ee133c1cd828702a20a6c14b8121053e3cec7308089039e062c4698553028e13ba044c8950d660c3c26785850b12154c8b591cd031648ec8d282b101c605c41ab875701120a7214fc6ed0f7a214c1d984db23990a6e359888d0daa073c41f883d0b0a3cec8b185531cc24734546819d17cd0a5e14384cf008203fc03a806102a20e6c14b85f70bd617c45d9801117610a5e14384cf008203fc03a806102a20a5c359830f0dda0e6c14d85190bea0a7414f91cd0aa616140e783b311a61ef43df8f3b0f52100c1a1429f97ea00445fd429d861e214c42a8f3b0f520d0c201834485370a1c267804101fe01d4030815103d60e6c5d4429787361bb437985e70bde2ed45d8822f05ee4a0433a822b1fa20fe4101ce7d05490546359830f12060cb43ce879b238a1e9446587bd202639841d983b1056a46e4083817101c605442018757011317ac739407581fe0e6c092839703d601047a5808900ea0a5c2a9820305361124550854318910a6e101829d026a0a6c62081b109450a5e3768585039e0a5c101829b053b131c54a429b826a30d40ce870a852f39bc101426b861e471479d832d1cc206740ca4203972a150c53a41f78dda15d41cc812500d601a4012801b07360dd497e812507323e5c2a9806901fe073c5be843d00be23ac97c892483a705c47de41d1833a365409a8be483930ecc7848856832b365c09a8be6831739bc1d987bb22c647340c0412586c201040f58363024a062c4d78b030a222cca0c5c54d096d049e13589b1160604ac5ed4125873607ac02080ff06c604940ff84630aa6473442c87c3076605dc0df8b76824b018407f839b073207ac02083630dda04942a9819a824b049c0c08125030b27242a68992824b14440928a7c83032f942a18a8a824f11240938143945a15344d64127889239bc0ec8b0a824b07642a18be5224a4732090c491151903fe1cc81eb0ff1035e2c281850335025e3258e56811b10ac634404180820d84046406183d60e5c5554041811a01041cb81eb07360e641438f4b00c101be5c68a8f026a3012030c6ed074e16240e785810aa64794030806f23063abc639406f80de02266038543151d01be97c8f87195501860e7806100de3e1c86192f905bd01be03780759896150c551406f9d5e2a84624819d218501860308c1f1d5e3072030c18b19aa24d4531906a808302341b0839703d647940208399074e430a020c08d0dda01042c2818509dd0106020857d011202340b3856d03d60e6c04b806100ea01bc8229061260a0a7415182a1028639f486f90d3219a435407f90d9040600f47ac933a80df15b4046857d0082025c03a8167099e037406b806f207a0d5c3ab918d23ee1cc4090904f053e47b48234121872e0e6499d904720a20a6c12a83a7209a329c824406f8afa023404b806f008215b403a80d70322059c0f584cf07360e5c1cc9305053a0a8c0a18e7d01fe3bb40308089213244ac88590ef223e0d5c1e68203007a2e1206bc397073205640c083a720d501d60378167072e0e6408f803b032205641d390d701ba035c3b485cf00ea))) (q (q (ReplayFast.packedGroup 6 0x117600d8db088b7006c76a444980364042176c01b05d910ae00d8e108843006c348440380364b82200c01b2589089e00d822687d7006c1f543f580363d8a1e6c01b0e3d0ee600d8eaa876f006c64a42f180360bc2148c01b2311034600d80d0846f006c8b54035803600d20f4cacf0a9e33c20efc3e71599040e2a6810283a707640958e6e80d701ac68741a586163574265879c82df18840d241418b1a38ea09dc54f0a8633d2081c54b159903066118ec716ad02be96380ed060d01b6770853280d7152c67e40699a2233fc693405f83be281a014c01b0b45009e13480ae804b1c0c148401b80360dbc013401b83a601a402f8029004e0bcc42e81410036009409d80c124222224001809910d501a601480270036009402f813b00d601a4444806d078a040a0a0c01b004a017c09d8029004e0bcc467886100da144445d406d804e01ac03483c502d500a6014805f86da009a014c45b1eb6074c4938069087601b41338029003611d41fb86a90b6e222400d80250282009c38381e90dea0fec1dc855320d605bc02f846c83fb1c141fc41d386ce009a02fc51112a625646da805f129d05be231823710e9040e59a81d3089103362af91ba81970c2435c90f510a6215492c91c50f523b441a240b78aa6256a02fc06b25d5009e0b780b700da1774013805f019a032c060806b00d2324420186c90d8e0eac0fe8923110223f44b2843d029642647e7810302f6426c6f4907e83fb009c20180cb00da17740668c910d920dd4363865303fa263443f89630a0a0f320fec6c7004e07f41db846310e90ede0138505046f13dc43741fd8d8e1b24013806b079a220c47f8967029642bc2f8897f02e708cc7e840b7816e24dc2a5894e82df02dc013805f00d205bc0fe8925130e220c21d843d08ea4bfc11b866d264a05ca0fec0b7004e017c0fe8475221a21a448e83b7079b01b41d441fd816e009c02f806d126207f48868869123a145c1d4c5dd063f18944c141fd926202dc01380cd00da01a4014843d247a08dc2ee84550cda489c0b9c027018207f449880b700be0f340f181730a2e142c4aa417380d217ec7f190db21be43542388fc682df017c3a984e9123902de06580b702de1bf48d486c507561b0c013805f00da01ac493847510d223ac48b814b2112425c2e4909c82df02dc1d485c3004e0f3406680cb0caa05cc43d897f12f20d8c1d5811f02de427a0b9c0b706c60c7c21080b70196170c066865502e60dac1fa417380da01ac200842b02e642442e890b482e7032c1d5806902e63ff2215c06d00d601a480681731ed10fd606583ab0b86033432a83cd0bca263447388fb0d6a0c2407285c707e9108605b80cb0b86033432a806d00d601a41b1831f02de10847b4817b1fb217247e5431f81960eac2e180cd0caa009c43f88830bca18ac899416f82e205bc22e40b787520c7c4be806900be248c21e848908760f7405b898b08ea10aa05bc0b7131d11260358069166a05b67e4816d1f7d0ea618f83a908b51086036806b211a428c2e490ae87530ea422484b700d210f406080cd094a3d2436286951e96009c065806d06d64cdc1838267042e13c421084911106219c25188628843030406583070b8625642718420892313e424844f191be259c25188f2892301a4060843b004e00941b591ef00d61282224c4e9075110ae01380c103fa24c41e6806d110225540f1850b0a590ea618f802700be032c886886906d60d8c49288d511d60eac21589210dfa410430f8f03122e085c1d4442b924a170c06680cb00da196422486552266440c1fac5c922510c7e013805f0d5e10ac1fa84b70bd61b5442387c3092221a448d831f04be08bc27888b4863f17ac03680691fa2099c18f910689e30f34035806905b23f3449644918d5e10ac1fa84b70bd61b54422872500d210f4244849124c225fa248c42b0d5e0fd425b83cd0bd61b54422872500d210f4244915b092201a41e686af0bd61b544228725087a12248ad84f11176152c45b44f18b860334065806b1dba4cdc328924908c61002248c5eb004e01b4034887b10c23b74117887d04ce0c7e169831e87eb1abc0138491107e1b5c27883f508ea24c428b886e89e31abc248883f0dae009c1db8868892310ac013805f238a13c424888691236187c2e09179042e235419881311cc913c601384f110d211d491744f1804e0f3406084f11cca11d449881fd0a2e078c27f85fa8a5b433c27fd0db0b92438a278d2ed08ea493a25bc4b712a513be9699158894307d40b5442b841620fc404858d0bce169c2d583dd08561246034843a88bb01b4034890b1fd50ede2888e64804f0d84013431f8d5e0c7a013c05f004e244218fc627063d08de03688e4804f0edc10b849108ba0da41b984a1004e252c4aa88d912a617c40fd402780360da41db802708ba1244250823704be02f449344a186d2085c11784a108ea49f2250c3cd11b2138c5fe43b780d601a4012801b076e0da497e43b7839e13a4248845d00da01a44a9836906e625541db85f10bd6099c4a5894f002212821dbc9550d660f3403686d5108e1f0c1db82d3264513a6034843d0932249a271cfef117512de2a5893c894718ac08d44918a9a152c44844758932394a210c0cd019601ac3158655084111b6435854f10b9116e22d895488d71c0c05844638a22) (ReplayFast.packedGroup 6 0x182e2a58b608c13040c0b384cf0b8601ec2fa91bf107a211c8b187c306da178430285ab05ce238c4708ba11f0e43d48de83b1038e487429f86330c6a038c94e4605a37e20f43d29163107e471426783091d8a0cb487a91bd1dca46840e692c31f52483a2f0cc390b6f153454c434d869a099a25cc4b90c1103ae2a78ad680f703ac2f5807b094316dc2b3445b8a96354203dcfe700f5110609885110bc103ae075837101d60ea62a5854d15d90dc66a3854f15fd0d4e1688532869729246ce851714550c0e11a822900690a4e1498553088103ae03d861f0a6203ac05583030932009444a870321da0d4c08b8703069642121a9c30306a603421a5c4870b0103ae03d85310e06187c44a80eb0cfa4cd4181811700f6187c298870301d643b499a8fe71dc2195c242861682b7040c2f78f2881d701ec2988fe70c3e0d741ad83a9093e08d438186410cea056c1a5919f01d638f4367836104c618141be84a086971b3c1b0826306fa18f20adc497093e0d7435488950d96182c0ad811708b6461c1b887ad06963892320c497112a0e7a1d4c07b0a623f9c381861f0b823f4496a805107520fe433a8267092e33da1d4c07b0c3e16ec2988fe71fa23b8438183a9266a42148f38617890e14cc30b43a985de0c0c2988895075118f680481028c2f040c57185ef1b25182e365860a8c2b39f473c80ed259118365828af68c17187c77084ec8c131b2c96b43bb8e0a0eec92a89828c0b128c2f78477135107f618081fc8c0702ac01286018606045a03dc07b0bfd15a62b493431b0917fe10782e385c62be22fdc9a70a9a28922fcc0a9170610fa2f6cdb30a9635d22dfc5bf1b0e141451345bf8a2213dc51b407b8bce01ec2b3807b0bce16de2a685a38a962ba22b3cf2915f515965e0854b17a513961cf8266897b0bdc40544bb948a1424512405b80b60fda0f8c1f11dcd117e32285d885e31a7c29941f38e0a225477485890ac207cc06882f119810e8e1d180d08887117c28e844288db12ec25e8455035214da1d4c49701a10bf62a7854115e906b638192b5076504ee3818e5e80f706b41d4807b05fa0d84236855f15c63e4c09d446d88da06b224ecefb076511b612786c90ace139a1d4c07b05fa0d8451143a1995a17d4662407ba19201ec1d481ad049e0f043128983074238d476b43a9849e17740d6824f0c4a0ea44ad85670aa646421d4c2fd0b4615142b8437780ba275a17ec07b049e43242df864700f6225498e80d0835b1b3c0d682fd06c20d6c2db83770a0211b21bbc2fd035a0d6c1bb85a485fb06b41ae83a9195e0d740d683a906ee0bf220bc49f01a10ea60d686cf07520d841be43a9835a093c1b083a909fe127427241ad835a0d6c140d1d122b906b603d835d05022f84367841713fa105c03d835d050202f45f085e30d5a15946628b4b13ea087c0d685e08acb15345618abd0aca26622f1cccd0a9a2b2a20bc07b050202f41278be10d92420c20b86d1256e178c2eb8a1f1b0a2bcc10f812b03b21e7c19845e389ee144451c84c51469105e03d828117c2126401b8416817b0bdc05e45d78a0a175646e899e85930b2427b8505145d105e2e786b1082e17545178b03093b0764095849c8bab405419f45cf9b1a152c6aa45bf8c8a17722dbcbad0bea2f722d5cbab0bea2f422d2cbb90bea2fd22d1cdf50bea347a2b8cd130bea36aa27fca550bea2842140c3610d9e02ec1bb8281254236821bbc7ff13050bf665885f519bd0a061ae853d06c20d6c22b837703f20a042a28fe1067e418435689fe83d31e4c170407b89fe01ec2f385f11b5e179c2f8857080f701ec27f85f50be20bf468785f50d9e07a22cfcb270a9a36ba2bbc54b1ad515c62a68b2680f701ec2cf84ff0be20d6c2b8407b86ba13fc2f8807b06c228ec2d285f10b4628ea03dc4ff0be20d8415084ff0b3e17c41b085770a9a01ec24a8a2a8b3f13fc2f8859f161116962888d888b4737646c48131067f1b5c2f091cb107e16a4342833e8b3f13fc2f883610b3e0d6c544459f8be226ac282856515fd15ee5eb854b178915de4fd8cc90acb12a409886b100f620fc3f685650bc115c62a68bd68acb16a426644ff8aee13fc36785710af513fe2b2857b0bee13fa2bdc5eb163a17dc56a85658aca0bf63658895049e4a9446d90c90b42167496c9075006a0bf403f82c50876017413345798abe401a2b2c5650aef2c842a68da68ae3153c6b54237846e16222b4c50509ee28922b2c35d0aca2c1c2a68d848acf1a7c942456586c2083c6628a251b5614142b2420f8a9a083a2b2d1bf108e1f0c4c185558cba0ec229dc53b1b4514f69068d5e8a77153458e452fa1ea3e741d8452d830648da27fc54d177504060b4810089e318fc77844e99e7606d473044e38e061612227c44f0c21132e0e3847b0c6a078425bc53f25391296134820c83d3153456c4103820607a205ac30f0d5a0a5c8af8f87107e20f44238935038e3cec3d287c308f645641a183b101c602d20ebcd2903ae34da248c6490c96034209dc13b0921128e4cd854f140112465698541159911d617482f501a111b65db89c70a0a2eb2176c5f10f8106860d08338853f0bfc176401b80360a7a048c01b01210b4600d82d08267006c09942a980360aa21cfc01b073d060e00d8182822f006c08b43d780360f5a231c01b17d5)) (q (ReplayFast.packedGroup 6 0x37e2229c395046649440878004823b0c8c08e41d783ae316221fcba709750c8611c83210a960cf65b38db9067a322a190ca1d1aaa0c8463f44079822152c60741f38d460c6c5d741ad83e6005403d833f0a621acc24c870307ba0fc40d685810e521eea1f8c45303a315340e843dda3aa15342a58ab8878f276c2a68994823315344fa40f5823203d21e0cb4b18d20cf4663426198ce0cf465e41f386ce07ca0d0c319034107ce00a81f30c3e4a0c29884990156098421e41f380f60cfc1dd915d002a14c424c807b067e0f0457c8a6b15be207c2a091c515ea3b9c0f987bd039e0ecc8ea43c180f60cfc1848531002a12642a1854f1a7a2d846a08d45043e3bfc1ee8ee703e610fc76d808103e90eee359854d0a962d845738aeb098a29ea1d0c49903590d962a6854b15c21c0453d433f867e0d26612854f15290cfe2a6854b15250c963639222863f3ee42fc4015802a040a0adc39b0c4221c411682f70e8a0abc1338369241500562f7801502b6168c57d429d8c420bdc0448adb045e1854157425787c20a72129cf3b0f8613ba124cc2f0a9e2a7a121d20b04cd08e6618854f154502965a68cdb067a31aa00ac103002a02942fb837084330ec491a8f1a83bb04fc00140a5820600542fb83a8802b005400880a483b71e6c3d291a0814b0054941823304321b3c00a80a52506085c30f807b03ba13ec38181db0c4a06c46898c2102362eaa0d8c50103622bca0eec0152506467402e81dd07e1086600a92830466005494180a5042e187c03d823904321c0c18f81da84732f6c7628c42843303d4762847881eb1fd461b40a5802a3bd400a9283233a0174052850d07e203d494181dd84aa0f02052c0a501831c0c29840a5814a005494182170c3e01ec0ed8625018215345518ec51519030630f895b0aa60154770853315c502960528703018214342cd40c1802a02943819283042e01ec08c8ec508ad029600a80c1073a01ec1d39283233a187c0ed86450149076e33a818384a61772052c0a50691030608180150c3e1aa492381db0e0a0054941919d04660c041fc932503ba1404060818315e6150c68241dd802a4674382807b2506076c18083f9264a08cc10b818319663b1440d4183a506187c91f919d00ba225416881828183005403d80c083b7005430f86a9248e1c1400a919d0c3e0c041fc9325233e3b845f88ae2830746748cf8bf0823315348d840c18b2a1b1c22f9283233a017435483f107820c9412b87370149005600a81030bea17dc6d381030bee17d430240158182005408185f50a0214346c240f589ee33ca00ac63d01ea1884060807b002a30e42b88d8505ee0a5c7518625067e366200ac63d080e030407a863d002a077431082870cb201ec16f82f70dae20f48b185450a9632e414b91bd0c4a19d43818def12e625c411c401582320db41b3801481eb18f406085c3030603d422a81db080e15c20edc1db129a28946d28d850742052c8af8f87052e2404757883d038e078423d863506221e9495441db901e3e1c75781cf0aa6076c2718d5e81eb18f40c1845501ea059c171880f052e457c7c38eaf08f6211c0e387c307620adc071853d0ada153445288a31689060e1b3863d030603042e1807b05be178436b883f238a08642b885a525ea2c9210cc5ab0dae211c3e1883d0f4a458c41f91c51d8a44d410c92f5074206fc7c3421986122c1c53688a51586086414b8f87237a0ec48d0847b01c6156c90c41d79c122dec64c826d1e21060e31e807b01820b7c1b685e1139e44d42d5401580f637342b885a509fe005462c40c183ae030431e810306d2185a060c1d701820104363807b112a090c124822d0c7a34a42fb8e0d0c42060a124c1030c7a075c060828700f61b3c2fb824906ca31544bd897722be20f48b1836719ba0a5c8de82398c6a08e2124c24303ae030402086c700f62254310822d03070bdc43882af2416099c1248d2b000a014c0c1810c867f1c0c33a424386d2075a11cd15f108e1f0c14b847b1f0e0ec40e3808a83af075c11c85710b4a13fc19f807b0486316219fc07b0bea308c121c6b3061223d208cc621112a251c08c86470776100c1e341d781821b3c44a82430ae2169419f85070a1a075c31082f708cd0cfe203807b0bea34cc611858f0d660cfc26185b084870304304863d0486040c2fb850d1b4d090e31e862105ee090c44a850d0a263664233c7030cea19f43228647082d115603d8c3903bb01ec2db40c1818203d62b8863d080d030632081dd0c820304267807b0d9e18f41b385e101ea040c1b285f719ba25ec4bb8da708ce294207ac07b0bc2133c07a894d129228946d283a1052e3e1c75786350c66071c0f081e31b1e4a7207ac80f052e457c31288470a9a48742a5853f01ea1f0c1d882d30cee2c4c24b84551c6a3562233c2971f0e3abc31a8633096d081e60a89e111f223dc61c8c531d5e081c23384cb130519061b480c08c0b153459040c1847215c42d280c10da214346948d33098a2d5a060c5a5080e01ec2fa80c08473181411c81dd8c7a185c0ee44b7838e07840f184b6847318f42d5807b0c7a46fc41e87a51d5e154c4c186250d8e17848098309047224042ed814723091816302863d02061434171460582ce170c31e807b0b5618142f0463d8bea040a30bc5190a1a28922d5d1c30b55) (ReplayFast.packedGroup 6 0xc842ea40458022005428c83dd008a040c35980150daa211c3e183a101f5011635986d5108e1f0c288851715ee07641d940198d661b5441f91c5235e07ec022883d0f4a0c2499088190b1e3ac46ae821b052a1534904830d0a9e150c1e7871500321c743e4850107d10a5602286d5107e20642c78eb11aba086c9048105079e0a54559415d8dbe11aa008c33f0322057400881eb89420a5c1f840f383d603cc515437f9da23b9219ed15f107a1acc1848466857707445814271903e0124758858f0d660c248d7821b0b624c841e781050e321c543c2871d0a4a149c95686071cc20aec13843218a9615344ce410f821e32fa088c111222a3a1466b42b58e060ad203cc6b700f10c4e0848fda85d71b8422442df811e118a156c6bf1cc5072e0e5931681671acc0594285885a12fa130c61d134108e62df8dd084130af449f41e3912a10820aec6cf06e9044656189a703c62c4a086c7031d9902961cb838e806f183428484fd15e500461b48037045a0294002839b0022043407d862105ee0abc029852902ba04f42478438821b00dc08682f701f5043601b822d014a001418b839b01f61884157920b00a648140ae8267027a031433b8111088503de15782ad05d20a12052c367014a00dc1ad822d073603dc36381f30672043434f85df1a56096412e884b20b5081e07780d083af120406840f7806e0d6c05286cf01f602f405d80f682c30f941f18a12814b00dc1cd822d014a03ea07bc3a7002a44ba052c62105ee0dfc90582ae806f00dc119928301f500de1ad836906ce03ec35585c3002a1b3c2988703006e1b841ca80a505be1bd407b84990cde19a41be911922a61b4c1f882b7107e20f40b088091032458c3d281d703220f7419f81030c6646f47c381cd0625075e94a854b1852353c0a58a1681ef1c0c00a81d707760fc2052c53101f6005410483f110ae20fc4048103014a17fc0c883dd05d6163c2ea8ec301ee2b7a052c015141a185c28685190b1e16ba01bc0fb0a6202941d380150d9e00dc24c837d225d00de16f8703002a075c369883f108e3cec3e1820723ae189401b884f0cee154c1698587039e0ed42034037806e0982103c83d0f4a20fc79d832083af0b248968580814b170c2678209020600541f783df014a08e43568207234620fc40481d7184a4ccc61641d7802a152c1f191c9187902961d380150d661b4c41f8f3b03ae029419e82618782152c130433d816a44841f283e318e90296052840483af0e9c00a81d7200a0cf21efc3a70c2e143428c8a1307c64482104c499041210da189c0e310ca47247588049244a0f7c1a1834106220c4c0318ef884c309845a440fb81f60dc2233c58f1aba13043c143238a1a146451740a5816a029218ccc27196506b62c480ba82c30c5c1ca90af02c23cc440e411982322662087c54d157903ee00a819114520fc205bcb3b0a9a299200ac07b067e06b41078015016d038650985051a75005600a8895063208cc1b486a9064603842ca80fb24961b943798339034204f42968111021e16f4518854309050c8e44a801506320d9c119836908ce17ac250801101f6492c3798339034204f41ee8111021e0c8c2de8aab016a0fc21f5ce0d0bce386214bc631052d0c6e367857686331a8418c831b07d64a4a23cc14b1dc910d66e485e71b9d0c962648a50849b30fc28889e6816f02dc14042198a9e131421a40b7816e038623385eb094102de23c80150a6202dc03d8467067e064410c84cb064a09344cf8adf0a0a150457980e115e90936288824c864b15342a78543142634f42828d3b01c310f494683251c6a020407044cb8d66064476286d7042e20f492591630dd616042a9926b07e109362a5899c843301ec19f86b3010609341ee821907e109363838f2481f708d407d4219861218a410c90f502360b4c42a821704ce1ea412644b789ee2c1a233c1ad06e10f5625a855f07010a861508d890a2228ea104c48f087a1b1c1ea820883e307c4284851713b510d659385e716410ea657184830a9e150c69e436580f631542f38c5c816f11e40d683710bd6064414080b708ce12820c8c1911d962bf20c8c54d0a9e351205bc07b035a0dc42f580150a62124c1f884790c52132c241836507da4c9421a81910a962ba457084b709ee02dc299419187e20dc431485310ace2bcc25b85330a72154c2be8f31191a256c0c885d686cb17ac03d833f0752152c574928906c90ea61d4856689072b8c24144cb80f60cfc0d683710bd60054298849307e211e42a6854f0a863ca469d8d3d07520fb49928435096e14cc29c85530afa3cc4646895b0322141450943a9a50e085c08d437187520dc2233d28d064a0b3c23344c58bd617c429d44bb8c52380a25bc6970d3e49c223cc1ad041f083c17185f106e1083e1d485f1041d119e240865287ab0f545d7429d80220a720d6c015035a02f4298437f86fe099a22fc0550a6d10fe4038d9083e3277c2888c3681a7034c2f3843e835b00540d685310e0612640f883f90c3e00948428be12406121c18081f50b0507c60f883f088a736cc2888a5c83e307c40d68531002a114c5f0845783ea3b9a1ddc03707b907c61b38015035a14c40f8870309320c0433b86250b02154c8708853238a01ec19f83bb0ace179c9098a8488a7480c94f43238646114a22acdb30a12)))) (q (q (q (ReplayFast.packedGroup 6 0x14298836900220f7c046811900c200fc730819300aa022c55e8ac51302179c55f8523118d022e1b38369005600142988011011a04640308e61074e1aac0da81b90376055c19a905f014e000a02ac193199e260402a40618d5a004430c87b30f6e210442c86d70df2017e28c8625004a040a029c47b0115013631f859d2289011e08381ca800b011c1168005072a00ac31082f7055e014c052809b03e6481490182b4808f026c1b48367009a017c18b839502be033c19780470341017e1ca81f100550136015804d253e0da41b5836700be115c1f3405f805604f4026c09b062e0e54640802b06ce013402f82330c3e3f4491f806080bf0d9c1b5805f07d10186172832f09c9017e015804d072a1aac0ab805e809b098c7ef804d0009017e015861906ce0da41ca831701fa0dac10083370462097c12a8677014201840fc80fd0a2a05ac02f40618462320408e82270052113a02fc51503f201841f7824f00be0702100c00506d20fcc127859a83e70dac1b3802b07ce0e540f8c6ab02ae14c20e0cfe321aa439486790db21b21c3c208820881370d9c04d801102e70dac0ca409b805618fc04d813d8c320094298409b86d60da401583950d5618fc2ee815725a20954002827902e60d9c1f985150756026c22340f784661aac1cd862325ce4cdc11583ed0d3e1a5407b821307c100ae015836b06ce0fa2092c36b08b100ae0b9802a822b1284088c62b06e1029618b8367045a09dc40582e9014903f66e1838c805700ac1b583f1032a128410782fb06e1036693a86d5107a458c03fc4a1062a0dc2023ceb7071d00ae1b3836b07d201fc11680470056096412e884b022900ae03f822d00560e6c6a9833880ff0364324864b0c4a0d9c08883a70056167436e85fd008e170c1b4836b063e03f409e807f04be09547d190ff221e4144092910a80ff189418f813d074e17f4204807f04b209743aa910f1ff243bc88580df0546499479b407f8c960704040807e83830c7c31283a704ce46040b185310ada070409ec2a1032903f61b486ab0d8e07cc8058baf0b42177c1ec827d04aa03f467540d98b3a044406c869902790366023914506ce0e9c1b5836904c6097c21e848901b244bc8879131041e19740f841c1a0a241ac84c90d71ff200e40de866a827b1674088802b06721bcc9678612822300ac0028263190214c412a8047087a126c14b407f912a0a5a015c11104ba011c040807f06d204f4015829682230da4138805b0876011a06cd2b313fa0bb40ca409b83f2447c86b811121dd011e1b582b100120da41b3832706ae0fac905826504c6097400283ef074e43cc8369053222244048908047051e036410082230ede1cec0e0809a86af0da4202804d02060fcc1ab42b187d6098c1b3836b06d2099412e83e924160ac408ac39b02290ac62418005241612bc08183a706fa44bc887905121de0ac414782fc895f16744064483809a0fbc1ab810288e711d4133432f819e3e6c19742b18bee17d415843eb87de0faa202c369080911ae27a8b0083bf2b3c0ef8ad486bf0d7c7fa841d22390d7e213840f1fed095e1e0835f0bde095a1f9c27107e5119e0f580aa88c701441bc917b010911469638306889300446ab44478a2a44ba164c9b30a9626d2150c2a10ad234341644443993e32aa121cdb704863222209c413203636b2214c5c70b8a43f2062c0c3018a195220ac2c5060d05062548140869f1ae437c834f10a9104e6de90011b710d7e2f785f51b450d5e1ab8429088644f4209913886af0d5c1af913b082a44da221c41f081a450a1f0c95d054d0f061e083e11b5110e631f8024885b471c6dd43e187c20f946b643c187c60f946a442ed85420bb42b4418187820602210c5e514c104462d48110880b09c41f983eb849e040a1f4c01103290f9e0088aee80bf017c4f943dfa5a218fc96743c79ac614246a343c187d617ac2f88e028777144407043b58a222932136c30f02cb09b43188164870b189c25d438188e6298219ecd730a9e2ca218cc3e71b750c3693a86d485fb2de42f98b86849f40243a18fe5049d0b8e30c867c80c301844d242b1992e38345288c55007e372214bc4910bb9001e003861284e300c4011813c842748140618212807700ec01c8002849f1d0c38b424384da2d920f8c2b1165d05663658159019907ae7148ee6836347f4535414d9a52146452a40559586067466940498c420bdc1278243055d00de97984471d910046008833e8033085c2d64011832200441b480fb006e004429886b3002a01541ee86d5107a458c00c8ae3050201241c281fa80930bf46a591751a8500660b380150bfe0a0400c804880ab38d42af805508a100de01b8369002100de14080fb002a00440a680370d661b5441f91c5235e2f8426381b1020500de35986d5107e471401b854f25ea34fc27e8d3a829b0a0407d801503f6085c0a6928303d505360088015029a0a0435986d5107e47140b3801905c64bd425b414d87ba00441408049802a059c2ff86b30daa20fc8e291af009206fc8fa40498d6645b45f780490daa20fc40c8eb10b1e20f43d28f3b238a0c248d7821b0b620cf49908271095a12bc4b74045829a0d12008c01103e2011475489e483e301141e38045002200543678511031607c418c855f096a310c1c08c3b0c6245a2022c045052b) (ReplayFast.packedGroup 6 0x5c03d83dd267a153c2a5819107e22aa444b889b0d5a42a40e4826f118e45a439181c70c52014a059c28100fe01ec05b85ad043602cc14385fd0a9e152c07f415d894a42a207fc3f11552225c44d86ad2152072439182b304e6231c8b480e31c2a11ec0e3918a816702cc03f40b7802e0f7203fc53100fe03fc05b85f101b32bb42a68d46816f005c07f814d016e170c1b8833f07ba1acc36a883d108e458c3d287c301b20406494854d112503fe03a820f016e001400b854f0a96170c1b8833f07ba0a0444d86b30daa20f442391630f4a1f0c06cc3f103f60c246868ee5076246f48d0862d039a489444640b7800a0fc42b680750d9e02dc6b580d8816f005c03a82190d5a215c41e88470a9e152c3d287c3016e15945628a9b0b5a223492f8ee5076208840718100816f215c422872511ae1184930837080ff005c008807f0bce17d405b80eb1aea041c68040eb8bea179c008861901d600145e08c2b19f602f40128b610c4a087c08d40b78bea005c00880b701d7041c08140b7912a005c00886190c0617d42f380ea80ff005c00881bb097a01fc05b800502ca2f2205bc00503420a0203fc0b7002e004425e800502ba4cf403f40b7802e004425e8703016e18fc2ee8259038102de00280b717c2023205bc857107e202405b8d2f01fe299a05bc0b70ac906ee0dd83f0838318644a241bb802e004430c8703037645a4312892b10ae211c3e1883f1e76471400282811a5e2d245348037168506ee42b883d22c620fc79d8809002e004430c854f0a9645a431280250206469c341820d04d20dec554405580f601520dcc61909e1005e00b8530816701ec05941b580ea17fa059c0b305010686697802a81ff215c41f88091a5e153c07f8a6e816f153c07f8a78802f0d7405b8075041e0db400b40b3a67a00ae30581b0802f01d40d080170bfe001414085ad0436088419f81910d660c242c786d524be0ea46ae883f108a20f428f881924121c943d28eb1020a0f3c99087110fb611a431483f0802f01d42ff81a1029a4cf400280b3067e1acc36a925f107e21144c88f3b0e4a0e641798017101609a48ac802a834302dc1b840b38166128498a83f0816702dc63280b306da0014079824d24be2f5c28889d281670db400280b724ea1b4c41f91c50166068403a85ff06e2235c1f883211f16118450940b380ea17fc05b800524ea1b4c41f91c506e20fc414084a1067e3e2c46b929b0166118456f41a1833e27448d789e2828b1c1c180801505c6125c30c8ef10c86225420b40b787521c1c18080b7112a005430c80d185c619d424f84970c86034205bc6df016e188405e836d23261a247d282b9019a157c6e18144816f0db4002807507e217fc35681a1016d025e30d8096819f018c1894097819e025a076c0ed05bd02de4c880b724be0a020d0cd2f05010676236853483272bf457f8afb04ee005a0b9c6290535059699e8b5c808f11ec023415f90e616ca0aec54f151901fe2a58b6680eb01d47f3807e829f10041a9407f82be042c0a783870daa20f48b1807f07e1053e298815f02ba053c367816506fa07ac05f41659fa2042c0c884a107e218c48eb415f80ea14c42bc83a882bb0d8403a415b860202fa0abc53924e614d20a7c35d00e9038607083bb09ee285203ac0751c5a14c41b88fd100ea042c1f881910c52215c7fd88450aa61c94859414d800a0a02092c5090769047638184de82330c8c68985111421042e7e88014820f186421c40fd839a0d6207bd3030f0e09f40679200817f187c05540b5875a0052058c46304cd02a63f884e0814f02fc0424069878201a2052c3191af50236046808108ad026e5b28d4901322c02046c34708ad022e6d4850b1be501d67e8801080c3121c160405f8c56199202acc550bd63142002c35b000900ae015803f9552153c63a402b8a9a152c553400580aa00fc119802b25961a6c7e88ef5000a03dc0ad405586ce0dac002802b007e08cc7e880112596162c30f923f1dea4a041d38369050602a402f805517162ccc6688d7f0132412a02ac14300c201545508c6318be0764237405580ea0c3c02a8b2d02ca2ca203acb4100aa29c2030cc0d156a110c5a9405f80222d446728ce9183a33bc1368c70807f00fc0b9405583b20ecc3de8f3b0a9a090c8ac403f805614c4381836700221b74058802b0a620d9c008861900aa00141b483df007e017c62c89eb18c22a8c24a820a80bf017c030808b00ea29cc595820b1d4a20fc129884680eb07640a78f8700ea179c2828193033a374c4c08de481172c940ec8f8708ce0532030c9af14aa023452e405f93e2328464c8ab70bce053a01fc33f06ce0da401580050a62015400883df011649d42b6830f0136018401f8e6100be0294053820b0bce163441f9169118e08fc295847b0216072a053c0110c3202d428c8467020502960c98b07130210fa02fc0110c3207647c3805f10d9026e2fd809b133a152c4cf409b88ee023610585e7107e13a4446408b811627646048a8f181607642f381c88117004430c87030116023404d81d91562082c41f883d108e20248b187c30a5e126455380ff0205026e7c381c90a22179c642408d8022186455781d91f0e017c92c408b932e153c4f6405580aa0d9c092405586ce178c1b3802b0a6201540ae87f880ab0d9c20383670056)) (q (ReplayFast.packedGroup 6 0xc9c1b7836305ee05bc33e85a707de128c0b0813f0d4e04341d3912120d217a41af819f0062007a053c5fd014d02fe20482568173410c0a7408b974e022a022c6bf0089024e3598bfd042e024a04ac1451d69024e085872281131b5441f88450f121c94013d155004e1992036ce5500d73e142088f7680b326fc59b813116c9013e0ff8041139d00d62f585ef00d500ce0758b40806318fc0924023802e14c200fc66d0cd2127c24c8529010a013c01082a4802f022477380170c3e3b8404a85390a66158480b8e350d52047436f80890e0601b4798801f006600c4011859917e202e496a85b9072a0e0c02c83d7073e0fe433a83b90c8e1b341b98263018a0a5200fc0170c3e3b8404a85330ac2405c381839f07f219d41dc82cf020600d400f919f25aa098c1274035a47e024c1bb803480db01b41b18194812717042dc8599060501b605f919d01a2005403a86cf0d52187c00b811d0b721a7c34a859907b6405c20d80050606069c089839d02b607f477880cd00da0ee42a982cf06da0df404940bf81a20a7400280750b6a1aa430f8017023a02fc1ce815b018d02fe07a80750b6a034400a86cf0d52187c00b811d0e060e4c008831d0712097c05f83f90cea0df47f3806d02aa44ba07ac0d10d52187c00b811d01123b9c8cf8ee102ae06a41c980c986c20042063d19f1dc23c3c5f8406f80de0cc2048cdd70b75005e00b808909c5005e00b80891dcd005e00b861f0e060244064856a802f187c91f800501a21aa43818563053a07b406383f90cea127c44e83b7029203d425c81ab03e20d7400b40f59e96355c30f8703018e19d41fc849f113a0edc31280d10aa60054008836d1ff6046489740c78ac622741cf40919ab63dc414840898c3e1c0c044857d112a0aa2044c0d10c3e43e424c80ff00da024404480c7113a04ca063c61f21f2034407f80910112125c3818675112a0f32048c61f0d521c0c2bf80f5074a3b0433a40898e06160424b813b0336031c068861f06660f0c0ce8375247e02240f6839d0efe02441c8419d8c3e03443818581093201b41e1819b01a20d84224419b8c3e067438191a90afa1aa434983fb06e6066a0cec61f01a21c0c2c88c4d055243e2063c61f0e063c0c00281f3033a4a0c068861f0e06031c0ce8703266907ce87c819d8c3e03442be8499033a01b607f806c833b187c0ce84990356007c96a419d81a201d46ab857d092e117c0ce40c7818e0aa207ac6a90c3e047438184970291031e06380c90cad034607a87031382187c06840f581ea2704300878683e30e8c1c840eb81d6315a0f6c27f24de390a0eec1ff03b907ae096812b172501fe259807e83bf037c79b803d1085076e05d8fa48397120421b40c381860b141944155890e466207bc15501ed072618481db235d07060e08df714a507062f3842083770b0c1df83aa83730d2c1c041b59d3a3a6c37a41a5842e3f420d0c2170215064e16c8bfc83070a4c37b41739fe630020a4c1491a2a1bd206ec0dd03d901fe03f8bf282db3384248408f811e2cda0b5c01522d105960a588b3234a1ea42a987bf0939057635c8343258246f20a9c22f00e9051610b8074824b167481f4107802a3ec2053c0151e31007600e80a681eb14c404ac0f5012a187c38183f90ce612141cf40f58c3e03d407fd14b264a496a07ac3ad0b2e03cc30f8f6681e7126429840979926025c7d140eb843e03aa076c21f1bc103ae0028b9a81b3076417c40c582d6346459a8ad103b205b205ec4810ca902de07981270c56067a059c4810581024e09f9079228e44240938f3f033d023e5b2813514e101fe60085e517f101e6062841480c3024c04782aa80a70184308404d824a49da024d1270ba24402020c5a7000a004c10b80490502014c00c85f101ea3b141e38013042e0124020828100a600642f380f50f1a1e6c7628309002201e403f85491ace013401b8d4c80ff2b9427e804d15c101e600982170f1a47143de8cbb1ac246d4574404180a60a0402480410be2179c03c8d63185e2bb4359830925e20db450d4079802a06e403c92751ac22ba418492f106da2862029c049002601042f8807f01b2179c00a80eb00a635d203fc041028a083a03cc1b9185501262988013042e012414085ad0be23a941b883af0022004c25080538e06070431f81828093153c02480530be2179c5658015165606e4598405380a6006600c801280a7152c53e40498d5a004c10b8049002a45bc2c7854b15f9012602085f50026085c752820f04d6128408385308083004c10b85ad050100de8b187a500f1004e00981b4802f01041ce4013800a14c41f8801300a601fc03d80170d5a215c41e916305020f740c8933d005600dc93484a100923c6c1b84049872e02f41b08048806f215c42387c3107e3cec8e286ad006e2a9c0d28ade8027014c03f807b002e0a041ee933d0056187400980b307e1004e18e80128167215c42387c3107e3cec8e280b3006f153401b8c748167215c41e91630d5a2a9c56f830b211e057426187828027054c1308edf1d76202c076801f0356004c2b0844d05e1014e00280530a96153c03f807b00ea0a041f88531267a215c015883f108a202440c8725016606442c791c9256205cc0ef80bd06e102ce42b88450e4a0e5c2fe84bd10160dc40c982d30481014e14080b300fe) (ReplayFast.packedGroup 6 0x1c34686f10dde0b1c12582a70c2600540a8804f1eae3c2c1448f3c81430b3c05e405d8096017203bc077014a124c29840779caa02947b5804b017e10240038f531e0e10ec7c280df007a01dc395872d23a647fc8f493271a163e54791932501423c1c0038f530de21bbc10883f501f203bc77582af1d063cb412381b31da502fe052804b0b863dac21d8007069a099c0cb824481673904726868d0d121a9c377868f08fa120423f8e450c223944273853301f6134422240a59caa02947d240af8d52040c0578e4d1f0210441f78f74815f040c35480a51c82103495d40a582061aa421289ca81433ce42fe81de813b388c0ef8e6c80f3001c06f80d51ce10176003826680971a3434486a70dde012c02e851b04aa177c03c833d00fe120416082550d4e1a2434685df00f20cf4326807f9e2a47aa03cc04b04aa1a24346805d0bbe146c00386a900f200543268f851f2a39547a98f231f5e1e5423880df0ba21c6c20483ee80f31a3437780b30c2101b61db85850a6101ae2e4833c80d33a4c2e48e8a80a71aac09f404b8876040c036804b0206109c2118e4c8097040c71f804b1ee9013e34686a70dde1d143098120809710bc3d840438096028201acf7d083a3e7a003c043009e001c08186a90d1a1a2435380351ee6109c720825b0bbe02fa027cf850087001c0818043083a104401a8f768087010c1328e54809b040c3548f9f08162452021c007020610642078f75006b250c003c8950d521a9c355803500a609940038043027e013c7438e2702f63a62021c6f10dd21bbc3558eeb009a3952003c2650d56001c37886e90dde01a40f58eeb1caa010c09f81bf0369010e021856d007a19ac92b8ebd0386380476940698d4e050c12c86a90d1a1a24377807b002a214418082ff01ea05b42ed4053806a1f8a021c6a703b500d604180350a62124c21e403586da1a34377853103de10ac01a847508a2032201ac531085607bc1b684750d1a1a2435386ef060e38bc20a8451018604847b74033843e216a003c0070d1a1a2412c85de800f01ac35486a70d562254003833d0086014c004807f006a0bcc07f815100660cc43d087eb014a01ac35486a700a6001c0218895001200d41ae806918ad00ce03586ab0d521a9c029807f000e010c1798151043e2254004803506ba00cc034c6ab0d521a9c03f80ff235e1e6c8b18e0b067a0c540c040538086001c37886e90d4e1bbc35583c51dd609941b68e55028601360ba81e4808714c4003806b112a1aa435380430012060402980790099014e17a82e908b9013635486a700121a34377804d05864b1c16e8f6e809b1ba48c082368087010c1b08f5f1ed5010e1328e5504be0964003806b112a1a3435386ef0286010c7d28b2302f645f42398eeb1f5e05248c04043800e133c37886e90dde010c0da807d1f49010e35486a70d56068c0348f76806b020c591829e800f01ac01a859f00d6013401a805302b22114392883f1e761a3437792c7000e07b40578e8304b23c8c16990550cce07c406d81eb0086483c2a687730a9602720f8c2690d5636cc5e98e0516c609dc5ff8c8483db00d4354853a80a701ac354831b07fd00d6346806b009a1bbc9638007112a014c01a807b0e8a3c54035868d0dde4b1c3748f2123e614c2029c68d00d6013437792c7000e014c1de8faf04b246aa029c06b0d1a1bbc02686890d1e014c27340af85321a3437780af06ba0102026c06b002a19347d7841305a607b4026854b1add0136354804d070a37fa026c413002a0104026883f10121b8c6ba80a71ae107b600a86a903da18c43138e0d0082013441f88090dc635f20f6c54b1aee18ac6bc406b84ca01aa0f5c25f1e0d079609f81b480d72254035842b0a6101ae08181e51caa250c03541e582061aa40f583ef03c907ae35486a7017d07960818e3f083a3dca0e5c6b72359067e26d83b2803301ec00c40cd862a0332076c23500e902962f280a501d902e68a680b882b3013418640cda1ea46f423d83090f861e8c39383b107661e348d080e3038e067a063c45b1b0d01262148048809b01ec42b804d018e1ac42e7404d818e1abc03d86d910ae01340668454809b01ec42b815900f61b6442b8361009905661ea8ed6819b031c357807b0db2215c2298db302b21ee2013c21700f603343c5882d004e0d741ee40cd860a2104066832a820304045c441b982022d120d5c1012449003e080800e8353040494e40cf8202033a0d3c1011df1068608082d4833f0404852419d820219ea0cdc10103c90586080870c82bf0404922415b82021d1a0abc10124610556080882e829f04048ee4149a58e04820a2c21f11161e3209dc13b051a0a3c795413b9de60a2c77b40d381ea06e4069808b0bca0cf2027c1ff00f6013a099c685091904962b48dca81332f1c5458099166d0406080854b0a9e226a08ec1450f1904660af881e822721cc7db410d8ae607ac54a813114e9041e0e582be81f714c408380fb0bfd041e009819107e2085c2c7810681f7005c07d405580aa17c4086836480ab044c02a814b1b8d044e2f385eb00aa04360a5843481ff03d4002807f026210b49a38be881eb070452c8a4f0be20cf2075c309106a46ba068c0ab0932099421e4097812e01d2066c681018f01ec36a40c5860a21043c681a10da9007e16486210dfe))) (q (q (ReplayFast.packedGroup 6 0x85c00a8857107e47140a6878d067d004600c80170095002600c801700120ebc00880191fce012e209816a8013006400b80090692006403a82170d5a01ec025854f0056022457f400981da05343568017018a1ecc3df8855076643d48de81cf0c4a154c98187870b0609a48ac8075042e08a40fd8009016a321c05c9172803300642ff40598f1a3ad403740098d5a1e3400481fa80af085c04440558a6600ca00cc00500320a02029c1a90a8606e2028c205034d000e0018198809f000c175404d8d7e09d2025cd4701122d62023c30924f1010e2258464808301d404b83ad045203da01ec6b9237a072c73086f9008e0d1201dc79b238a458c3de819f237900e61f2810280330064020403581c6053a019cae31a7a153c57a401d818219d200dc7e90f9e057c0ce8065068100263cd91c522c61ef42aa86f8800f038c0e3814e80071a3c37786a70dd21bc434480330006001c0048083010e006c00480330006021c04180070d4e08e412e807e8037133c276807d02fe3a7c74981b503c6006a004c6a9006a0fbc00180330d521a3434486a70012040c49780078006001c37786e90cea007400180330d521a3434486a700723e94041817f1d3209742ed80fe8073000c01986a90d1a1a243538038803b000c01986a90d1a1a24353801d006a00e67d28009801209742ed40358006001c52d401d8006001c37486ef0cea3ae40038f4d00063e9c01986a90d121a9c3478fa50cba3e0427680870b8a0cf404180550649006e2e2833c800700cc1318003007201f401a801b00ba00cc00386a90de21a9c37786ab003a050c27c8bd91b520204783805b043e00ec02c40399f4a00d602e8033007200cc34686891bda00f4001801b0066020c03e84cf0d521a9c01a80fe807b000c00d8033000e1aa434686890dd21a9c377867d007a177c04180fe807b0974019400380ba00cc001803984ba3c747d2868d0d121a9c7c085df00d5000e355801d027e1bbc00386f100720abc00e801b00ba00cc354868d0dd21a9c0da800313724acc12e80ab101a054201cc6a700ba00740a1801b0066001c354868d0de21bbc12e8039007a012c0298e891d1e16a46d4808b09f202ac0928e0b101a19840838e97054e010a025c0330de21ba437781b5014605fc77581711d7900e601986890de21ba435386ef0d560de401c81b50146209c0bf930f035900f60198e91014605fc77181711d6500e6019825d00ba001c354868d0d121ba435386ef06f219f42ef80d3067a16240518068803b013c00dc0330de21ba43778103009a063400d8e99036a1064749401b8066015c37780070de2014415782a701d2007402e86e9007a00e4025801b0b0900e635386a91b523c147d285a9007100f601980570dde001c3788051055e03a4030801d02061ba401e806d1ec9015e131803280a300cc5c18033009a06340c3801d020601743538051014a000c02b8ed91cce3c140de846b00f9015e019804d031a007402e8957030e014408186a70d56087c1b0836d17b22a2c0db8f2f007a3d92001c0071d123a3c147800280a3040c34486a70d561a3c5b2808f1d3213d42768b6e809b040c02e8033000e1aa437886e90d4e1bbc355826324160abc0ff805703ba3a24747828f04ba01dc0da80b105f90076081805d0066001c35486f10d4e1bbc35580f1031e098c0c48085003a482c0108051055e01dc02c80a5059609fc08b816d08060f04004804d1ee501de37780070de20abc35486e90d4e06d47448e8f1d22000c2d4828f16f1017601982630025016e7d58fa51f0a134403e405780661aac0c6813e809f020c019c033015e03cc01980070a39012e35384fb099e01f201ec4f500f900d635380bb09320df2019c033006a10f4081403b80360a9a01ac6a9081200d495d8033006a392420f8e4c806b00cc14280348073250c7ba4033815e10ec057840900ee012c0198e4d007600e47c7403b800e3d3478286a90de21bbc1e98f89264a016c1578e7f002602fa01cc0af081200cc72680071e9a012c782803d26021cac8e98f8100ba01dc1e8838b01ce170c0508fa6806700cc42580ae8067065c01980b3009601dc057805d009e01e401d80991dfa399c01c8056813301e437780070de20abc354848f032e013c35386ab007a015c73b828f1e4e004c0478e9280af102435486a70716027c2e183ff04a213e41b081c08077012c03b805d009e02bc20480071e863bdc01e809f121a13542e18ead06a20942019c0b3009601dc057805d009e102444a80070d5200cc0778f8900ae3de47808f4707ee00f498083c90e56474c07381d71f3100ce354848f0166012c00386f10d4e1bbc35582af1e4e004c05e932500763bdc7388e8f01360264019808e807717f401d804b00261bbc00386f1055e017405784090d121a9c35580c31cce077404e83610c1e1d12061c0770096004c02e80af08121a9c355809b013202fc7538e89100601f40bc808f02e604d476c84f305b2037205fc5fd0d521a2435386ab03be0a3c04781510c1e3a3205ec6ef000e1bc415786a70d563c047a38e7b1d2a0a3c04740b3809601dc02e80b3009f1a3434482cf0bb2013a059c0b3112a081c0258e31000e38dc711828f0dde1bc415786a9091e1a9c3558f270026023c71340a5800e04ec7388e67051239b2027c6a70d52) (ReplayFast.packedGroup 6 0x71476880cf001d018e35a86390c6e000403285cb0476016c77287bf10aa0ecc1d891bd05ae071c184856f00c646bc3cd878309b214840d4406382d206fc0dc405b86121e9c39387a9238a482442c87bf0f1a46bc08291bd07660ec410e81c705ae06840d387c7095a12c42b7855c80170c2407591a100b205743d481cf0aa61efc1d882d3037e15bc00580291be1002e06086750c322c7a000c6310c561894000800b0116029c03a400b804601fc76e807080030c2431586390d6a016c0318001001602b499088330f5208943df876f03d20ec202dc6250c5618c4039805b01360c2431b86390d6a001c8d08ee50b96051c0578553006a1ef490484a709d500d61d98035076101ce18486310c6e18ac31c86b50c4a01cc04f40afa5f200d491d4073804601ac05389bb118a01ca04fc06b013e02bc76e89bd119a01ca057c06b12ee01cc528409f80d6297c4c48073800e22ca02dc05b1baa2db476e8dc880b7008c0538b68808f0c2404986370c5618e435a8625015e011c2e38343000e258405388bc808f024c35a80af061218c43158625008e0ec43de91c5065a016c04f8131014e2d7a02dc06b147604c46c4404781261ad431c862b0c6e02bc0588065000e3b9411d858d061218c4169803507664be402387bd039a085c8e28f3b24120cb4082805b1baa2db4405806b191e28ec29581d300e5016e31b80930d6a02bc31c862b016201940038ee5006a4be418483b30f7a4714196858d2412011c312805b014e151c5ad4035838a00d2003c7270f5221643df86fb0766001c1d840b18b1a0c2435a8059068605740e387ab0f521fdc3df85d30762019c01a40af8b1a0c2440f81450f36171c8ab409f80460304049806b000a029c0c28a39146a26dc30c821f0cea0b4c5fe40998612214c42a8859238a1ea43e1832d25d23b9202dc47b09b2073408288090442086c2908fb70aba0f3c0b087fc808708f415b834e801b163402d821b0442038c04c821f06121ae404f8065001a019c99080eb069e1e9c3d5862b0c621f7c90487f705c20d542e987910f321e5c2d4800918f21f642b784c30a4215443a68042813f038c02d81c70612053c0ad83150ed615bc429885503ce47143d4837e8133071c18486b908f6155c87a885310aa471490487a9235e3b940b480cf0ed206ba02dc58d06121ae494c91bd02ba469447492f90436087c110885300ca08f40e280e3238a46bc76880cf0ed21e4c0ab81e705c2122c415402f987604c45cc40158a9a0052016c553005302742c24021805e00b4010802904f6184a025c099013e0274298403180b6012a001c0310005007e00f8002815715d400140a782de000a052c05b182d028e7ff800281434104001409fa352000a04ec6ff0005026e361800281331b04001409780b6336a04ac05b181d024e02d810e811f016c1ee408d80b6243a045c05b19b9022602d83aa810f016c0fa408580b627e2041c05b13f5020602d8ba480ff016c673407d80b62ce203dc05b171d01e602d8c1480ef016c60d407580b62d32038c05b169d01be02d8c1280db016c637406b86e6000a030cf4b0005017e0c2812d0406043200ac53103a2000c1b9805b0006001400b83dd002a3ffc01e805f00c22e4c0c280d917a501a624d931a807b016c0464015802e005401e8061852a016c00b83dd20de0cfa01ec05b000a1adc1ee8b93030a052c0ec802b00ae0ecc2ac855b0f7e1eec3ad87a9055a458c0be83450682009c87a803d06220af40aa405f80b60f7402f8bd6802f0d8c00140158a9e14c42a18d3b0006016c36186ff002a005c06b405f945641bc61f405d8d6a1adc063405b86de000a02cc3090d72039202bc1332349014e1568854809700145d140418862040a01fc433020500f603881028067143c081402b8a06040a013c3fd020500662268032802f157c0194015896a00ca009c063020100461f181028007000c0ca40098bd2040a001c01902a614c400c800900ea085c1f886ad00060534220836d064100261f88019029a004442b883f238a047400983f10022000c2a680090d5a006400a807514ca015c5484015829a000c2a68019001201d401381f68027006400b8370802300641f88017029a01ec08582170022004c5a78b3f119a046c0498833008e4a6423d82b7039a00d2009c0110006053400c810b042e0fc4356844100f6005c2b6854d158e2a7c456811b012620cc0238ec5253211ec15b82d7039a134c02940118032000c0a6802b0216085c03d854d0a962a4c0c98ab88013005400c814d001201d410b81fb067d00261ae801107e2000c00c80170a9600240098b4318fa005442b88450e4a017c16c8665014e18949338c9a8027005442b883d22c61ab46368f1b18dd00261f8801510ae20fc8e28009003100461f8801510ae20f48b1883f103247140018019002e0534370831d0026085c1148235066204d429f803300223d140c881830941004642b88450e4a0b447f388a9111e221c02f88ae801302540a6400387e2006400483dd0022186c001801900120f741ae8075042e001400b814d00b21e6c8b1803d022a43d419f403d829a006400b801100120f74002835d00ea085c02c86cf0f46211c01f830b237e1e6c46587a522c615b41b680410a3e0f54070818b052a153c01e4011803200447f3801900ea)) (q (ReplayFast.packedGroup 5 0x5940634025811e059c478802f0002047c0b181cf02d205dc0149099076e42c2010c167004214c40348087001e14c4012833b001a028c0b3812722ba017c05b812d14fe00b427c92a6804300340108167024d00860128035029614c40308031004200b402b40358a6201840068bcb025a29fa018c03300562f2a010c1670a620184012833b02c6012c0188bfb00422f8a018c0250a620184025803502ce003405b804b039e00ec92c80308077059c19d8163039e008408f80928043052c010403598062fdc5ef8001004e052c0298fac804b009400b8b92804b005c5c8400d800a00341404021804e428a006c00d0033005c19f400d811e14c404e91af0f361e94184803b116614c403085ce801712647ef843c800300043188017153a1894005813d0221002e00080170c560924002801700d6002c00086310c4a0304011800d05ce06145cb8619001219d412c804903760b340ec8a74801b18940538023002e01ac0008631001a27946298f83167a00246b281311879003600b800c8017000431585c30c4a005c002800b014a01ec03b86190182008c053867500f201f412f82590012087c87485d121ed002e000862b0b86189400b80a500ee186401280950a8e01ba000c0050016000431580190101002e0078001000a01ac0c2800b0c5600845ef8531029600ac0138057055a154c3df83b3039e00a2010c001000a006631882e706760036312801880170004318800505ce18ac312813d0af5001e26184c102260cb2000c08f001a019400580010b1a0c2431b862b0c721ad40038ee5015e00d43de920909b2003c023400d80020c2431c808f2342072402c87a70f5247143df878d076206fc006401d807200240a0400b80020c2440f821f0f421e6c3f587a51e3e171c8d04001867618c431586250002002c04580970033030430c867505de096404480488027024c007c0610a61002e000862b0c62008c03f86250c364c0c134800b0f36232c8ac806d00421e942cb8787011a0c2410a809100d6020c00780930136013a007c33b099e052c02685c70ba2058c853400b834a1e32000c6310c56170c000806b00160c243cd83050f4a018c8d0400b80461e3410b8fd114be4a6c209400180020c2431886370c5618e435a8625001601942e5823b00b63b94031830510021e348d7821d001e48ec00c84d9039a042496180130ea212ac258874b0272152407e4019a0de4a6c57c400f8002189435a86390c5618dc318800b00c60c143c6821d00ca172c11d805b1dca0c244008109094e46bc16982d7001e4be42a981cd09b214840d3819b00aa0f248378b21163e00647eb801c801f) (q (ReplayFast.packedGroup 4 0x1ac01e400180320034060802100d60a0400980ab004e00040158029004900ae6e68023012500a618489050f4e22ca000c6bd0612289452a808510f228d4000923921ea0d3c02184a910a6215442c823b229247143d487f30f86164c2e691af008a0ecc26e81370252038c2ac81a6804f0c240068027144a29540428a3509e600dc52287bb0741009e04780231b5613e46e640138042009c00980330a6200ac0308d84804f0a0400c802100d6295400090f510a647149094013803200841408013004b023c0118daa80270a0400c8021004a004c0078dcc80270a0400c80250046004a012c6bd061212a40a58027120a02a2003d29b0fde00e400384cc80470004065402180460036035800c803746bc0e4879b238a458c3d287bd21ea46f477283b10766000423d82b7039a038c0d5801b1e2618ea006c295000a005c0068167024e00840068131004a30fc00680210262023c04c90f50002012c6d7402580420034098808f024604bc09580250a620184014816902ea07540bb81e106920c2404c90f50d723b948de8833019a18bc23d87a90fae1efc1d8865d0cbe010401f8af300ce135c1e580510d0d00a60068021011e14c403083b3023e1efc3d4804b005e11e406340258a6200840068131011e027403080a300d200941848099062a) (ReplayFast.packedGroup 3 0x8f0096000400185ed0a620034050849900ba034400582db0c4a073c4364001800a0002001c005004201ac00a800d000212842ff808f0502000c00b8007052a196414081310a962a4c00d8af0800f0aec56f85d5239e0d24008830901963bfc312821f014e06c2000c28100320c2435e80010026001c00e806b004a0aea003c001002600242c68019001a01ac1408007028a007c0478023001e3632003c0010026006414080070002004c0048281003200e408c800d00d6007e00f8530800f04c401980090612001a012c08f00461752009c00d0a62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30545 : (runProg 6 (evenMask 217) (s30545,get4 s30545 0) p30545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h64 h78 h79 h84 h92 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s30545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z6858,(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4838 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5415,Z1788,Z1788⟩,⟨Z2738,Z5855,Z2738,Z2738⟩⟩,⟨⟨(R u84 Z186 84),Z4042,(R Z7198 u108 108),(R u84 Z186 84)⟩,⟨Z1073,(R Z4944 u78 78),Z1073,Z1073⟩,⟨(R u71 Z2013 71),(R Z5543 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z6092,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4372,(R (R Z7603 u31 31) u116 116),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),(R (R Z5019 u78 78) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2250,(R (R Z5662 u102 102) u127 127),Z2250,Z2250⟩,⟨(R u126 Z3303 126),Z6378,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u92 Z575 92),Z4695,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1476,Z5305,Z1476,Z1476⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5753 u106 106),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3521,(R (R Z6638 u99 99) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3818,Z6886,(R u65 Z22 65)⟩,⟨Z884,(R Z4860 u106 106),Z884,Z884⟩,⟨Z1830,(R Z5444 u106 106),Z1830,Z1830⟩,⟨(R u126 Z2813 126),(R Z5872 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4092 u78 78),(R Z7268 u108 108),(R Z294 u78 78)⟩,⟨Z1116,(R Z4964 u78 78),Z1116,Z1116⟩,⟨(R Z2078 u102 102),(R Z5580 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2962 121),Z6168,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z441,Z4502,(R (R Z7774 u31 31) u116 116),Z441⟩,⟨(R u121 Z1279 121),(R Z5044 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2296 46),Z5693,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3331,Z6440,Z3331,Z3331⟩⟩,⟨⟨Z618,(R Z4742 u78 78),Z618,Z618⟩,⟨Z1584,Z5346,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R (R Z5773 u106 106) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z6684 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z6928 u108 108),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4878,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,(R Z5471 u106 106),Z1871,Z1871⟩,⟨Z2854,(R Z6002 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z319 71),Z4221,(R Z7362 u31 31),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z4984 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2141 46),(R Z5609 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3046 121),Z6232,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4554 u106 106),(R (R Z7823 u99 99) u108 108),(R Z490 u106 106)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5220,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5711 u102 102) u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3385,(R Z6500 u31 31),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z670 46),Z4784,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u92 Z1643 92),(R Z5368 u102 102),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2612 u116 116),Z5791,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3617,Z6740,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R Z7078 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),Z4901,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1935 46),(R Z5502 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2897,Z6040,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),Z4289,(R Z7483 u108 108),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R (R Z5003 u78 78) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2213,Z5643,Z2213,Z2213⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6316 u31 31),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z543,Z4609,Z543,Z543⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5270 u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2429,(R Z5733 u102 102),Z2429,Z2429⟩,⟨Z3446,(R Z6580 u31 31),Z3446,Z3446⟩⟩,⟨⟨Z775,Z4807,Z775,Z775⟩,⟨Z1723,Z5388,Z1723,Z1723⟩,⟨(R (R Z2664 u99 99) u116 116),Z5828,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3689,(R Z6786 u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R (R Z6865 u99 99) u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4843,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨Z2757,(R Z5859 u127 127),Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4058 u78 78),(R Z7218 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R Z4949 u78 78),Z1077,Z1077⟩,⟨Z2030,(R Z5549 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6114,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4430 u106 106),(R (R Z7628 u108 108) u116 116),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5026 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,(R Z5666 u106 106),Z2254,Z2254⟩,⟨Z3317,(R Z6396 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z583,Z4709,Z583,Z583⟩,⟨Z1487,(R Z5311 u127 127),Z1487,Z1487⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5758 u106 106),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3528,(R Z6650 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,Z6890,(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4864 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1835,(R Z5458 u102 102),Z1835,Z1835⟩,⟨Z2827,Z5964,Z2827,Z2827⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4104 u78 78),(R Z7277 u99 99),(R (R Z298 u78 78) u102 102)⟩,⟨Z1125,(R (R Z4969 u78 78) u106 106),Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z5585 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6184,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4515 u102 102) u106 106),(R (R Z7781 u31 31) u99 99),Z450⟩,⟨Z1296,(R Z5049 u78 78),Z1296,Z1296⟩,⟨(R u46 Z2304 46),(R Z5697 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3341,Z6448,Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4746 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5352 u102 102),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2576,(R Z5777 u106 106),Z2576,Z2576⟩,⟨Z3575,(R Z6700 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z6967 u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z4886,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,Z5486,Z1894,Z1894⟩,⟨Z2863,Z6010,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),Z4236,(R (R Z7393 u108 108) u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z4989 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,(R Z5614 u106 106),Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6248,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,(R Z4565 u106 106),(R (R Z7829 u99 99) u108 108),Z499⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5236 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5715 u102 102) u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3412,Z6512,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z716 7),(R Z4789 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R (R Z5372 u102 102) u127 127),Z1659,Z1659⟩,⟨Z2623,Z5804,Z2623,Z2623⟩,⟨Z3641,Z6749,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R Z7137 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z4926 u78 78) u102 102),Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5511 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2907,Z6048,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z361 71),Z4316,(R Z7499 u116 116),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R Z5007 u78 78) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5648,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3200 126),Z6340,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z547,Z4624,Z547,Z547⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5279,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5738 u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3471,(R Z6592 u31 31),Z3471,Z3471⟩⟩,⟨⟨Z782,Z4811,Z782,Z782⟩,⟨Z1734,Z5397,Z1734,Z1734⟩,⟨Z2669,(R Z5836 u127 127),Z2669,Z2669⟩,⟨Z3703,(R Z6802 u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R Z6874 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4848 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5433 u106 106),Z1822,Z1822⟩,⟨Z2766,Z5863,Z2766,Z2766⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4078 u78 78) u102 102),(R Z7225 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4953 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2055,Z5559,Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z6138,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4470 u102 102),(R (R Z7703 u31 31) u116 116),(R u65 Z422 65)⟩,⟨(R u57 Z1250 57),(R (R Z5035 u78 78) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2258,(R Z5670 u106 106),Z2258,Z2258⟩,⟨Z3321,Z6408,Z3321,Z3321⟩⟩,⟨⟨(R Z594 u108 108),(R Z4734 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1499,(R Z5316 u102 102),Z1499,Z1499⟩,⟨(R u57 Z2518 57),(R Z5762 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,(R Z6660 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z6895,(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z4868,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1843,(R (R Z5463 u102 102) u127 127),Z1843,Z1843⟩,⟨Z2836,Z5974,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),(R Z4114 u78 78),(R Z7289 u108 108),(R u7 Z305 7)⟩,⟨Z1129,(R Z4974 u78 78),Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R Z5597 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3021 57),(R Z6200 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z456,(R Z4526 u102 102),(R (R Z7793 u31 31) u108 108),Z456⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5055 u78 78) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2339,Z5703,Z2339,Z2339⟩,⟨Z3355,(R Z6468 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z653,Z4768,Z653,Z653⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5357,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5781 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3591,(R Z6712 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R (R Z7005 u31 31) u108 108),(R u65 Z65 65)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨(R Z1918 u102 102),Z5494,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2874,Z6018,Z2874,Z2874⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4252 u127 127),(R Z7421 u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1175 71),(R Z4993 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z5623,Z2194,Z2194⟩,⟨Z3079,Z6276,Z3079,Z3079⟩⟩,⟨⟨Z515,(R Z4571 u106 106),(R (R Z7849 u108 108) u116 116),Z515⟩,⟨(R u92 Z1375 92),Z5245,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u46 Z2370 46),(R Z5720 u102 102),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3424,Z6524,Z3424,Z3424⟩⟩,⟨⟨Z759,Z4794,Z759,Z759⟩,⟨(R u1 Z1672 1),(R Z5376 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z5809,Z2632,Z2632⟩,⟨Z3647,Z6756,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z159,(R Z4011 u106 106),(R Z7148 u108 108),Z159⟩,⟨Z1044,(R Z4935 u78 78),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5519,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2924,Z6058,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z365 71),(R Z4332 u106 106),(R Z7536 u31 31),(R u71 Z365 71)⟩,⟨Z1217,(R (R (R Z5011 u78 78) u102 102) u127 127),Z1217,Z1217⟩,⟨(R Z2241 u99 99),(R (R Z5653 u102 102) u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3206 126),Z6352,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z553,Z4649,Z553,Z553⟩,⟨(R u92 Z1439 92),Z5286,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2459,(R Z5744 u102 102),Z2459,Z2459⟩,⟨Z3498,(R Z6600 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z803,(R Z4825 u127 127),Z803,Z803⟩,⟨(R (R Z1760 u102 102) u106 106),Z5405,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2677,Z5840,Z2677,Z2677⟩,⟨Z3718,(R Z6835 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R Z6880 u108 108),(R u1 Z18 1)⟩,⟨Z869,(R Z4854 u102 102),Z869,Z869⟩,⟨Z1826,Z5439,Z1826,Z1826⟩,⟨(R u126 Z2800 126),(R Z5867 u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z267,(R (R Z4082 u78 78) u106 106),(R (R Z7261 u31 31) u108 108),Z267⟩,⟨Z1105,(R Z4960 u78 78),Z1105,Z1105⟩,⟨Z2073,(R Z5576 u127 127),Z2073,Z2073⟩,⟨(R u121 Z2957 121),(R Z6154 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4486,(R (R Z7728 u108 108) u116 116),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5040 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,Z5678,Z2262,Z2262⟩,⟨Z3325,Z6428,Z3325,Z3325⟩⟩,⟨⟨Z605,(R Z4738 u78 78),Z605,Z605⟩,⟨(R u126 Z1541 126),Z5322,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z5768 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3551,Z6670,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R Z6899 u116 116),(R u1 Z36 1)⟩,⟨Z917,Z4872,Z917,Z917⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5467 u106 106),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2843,Z5988,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z315 7),(R Z4211 u102 102),(R Z7303 u108 108),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R Z4980 u78 78) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z5602 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),(R Z6218 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z462,(R Z4535 u102 102),(R (R Z7801 u99 99) u116 116),Z462⟩,⟨Z1339,Z5209,Z1339,Z1339⟩,⟨(R Z2346 u110 110),(R Z5707 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3373,(R Z6486 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u46 Z659 46),Z4777,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u92 Z1633 92),(R Z5362 u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2607 u116 116),(R (R Z5785 u106 106) u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3613,(R Z6724 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R Z7049 u108 108),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4895,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1923,(R Z5498 u127 127),Z1923,Z1923⟩,⟨Z2878,Z6028,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z337 7),(R Z4274 u106 106),(R Z7464 u108 108),(R u7 Z337 7)⟩,⟨Z1197,(R Z4999 u78 78),Z1197,Z1197⟩,⟨Z2202,(R Z5637 u127 127),Z2202,Z2202⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6294,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4586 u106 106) u127 127),Z529,Z529⟩,⟨Z1386,(R (R Z5258 u102 102) u106 106),Z1386,Z1386⟩,⟨Z2418,(R Z5726 u102 102),Z2418,Z2418⟩,⟨Z3430,Z6532,Z3430,Z3430⟩⟩,⟨⟨Z770,Z4799,Z770,Z770⟩,⟨(R u65 Z1703 65),(R Z5380 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5815 u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3663,(R Z6762 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4025,(R (R Z7168 u108 108) u116 116),(R Z165 u20 20)⟩,⟨Z1064,(R Z4940 u78 78),Z1064,Z1064⟩,⟨(R u7 Z1996 7),(R Z5537 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2928,(R Z6076 u99 99),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z369 71),Z4347,(R (R Z7562 u108 108) u116 116),(R u71 Z369 71)⟩,⟨Z1222,(R (R Z5015 u78 78) u106 106),Z1222,Z1222⟩,⟨Z2246,(R Z5657 u102 102),Z2246,Z2246⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6360,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z561,Z4682,Z561,Z561⟩,⟨Z1464,Z5301,Z1464,Z1464⟩,⟨Z2472,(R (R Z5749 u102 102) u127 127),Z2472,Z2472⟩,⟨Z3505,(R Z6630 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4832,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5410,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2689 u20 20),(R Z5846 u127 127),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3742,(R (R Z6852 u31 31) u108 108),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,(R Z6859 u108 108),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4839 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R Z5416 u127 127),Z1789,Z1789⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5856 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4046 u127 127),Z7199,(R u84 Z187 84)⟩,⟨Z1074,(R Z4945 u78 78),Z1074,Z1074⟩,⟨(R u71 Z2018 71),(R Z5545 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6094 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R Z7604 u31 31),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2251,(R Z5663 u106 106),Z2251,Z2251⟩,⟨(R u126 Z3304 126),Z6380,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z577,Z4698,Z577,Z577⟩,⟨Z1479,(R Z5306 u127 127),Z1479,Z1479⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5754 u106 106),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3522,(R Z6644 u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3821,Z6887,(R u65 Z23 65)⟩,⟨(R Z885 u20 20),(R Z4861 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1832,(R Z5453 u127 127),Z1832,Z1832⟩,⟨(R u126 Z2816 126),Z5954,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4097 u78 78),(R (R Z7274 u99 99) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨Z1119,(R (R Z4965 u78 78) u127 127),Z1119,Z1119⟩,⟨(R Z2079 u102 102),Z5581,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2963 121),Z6172,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z443,Z4506,(R (R (R Z7778 u31 31) u99 99) u108 108),Z443⟩,⟨(R u121 Z1280 121),(R Z5045 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2299 46),Z5694,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3333,(R Z6442 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z621,(R Z4743 u78 78),Z621,Z621⟩,⟨Z1590,Z5347,Z1590,Z1590⟩,⟨(R u121 Z2550 121),(R Z5774 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z6688,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z6937 u31 31),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z4879,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1876,(R (R Z5472 u106 106) u127 127),Z1876,Z1876⟩,⟨Z2855,(R Z6004 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z321 71),Z4224,(R (R Z7366 u31 31) u108 108),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z4985 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2143 46),(R Z5610 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3047 121),Z6234,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4556 u106 106),(R (R Z7825 u99 99) u116 116),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5224 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5712 u102 102) u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3386,(R Z6506 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),Z4785,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1644 92),(R Z5369 u102 102),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2613,Z5794,Z2613,Z2613⟩,⟨Z3619,(R Z6741 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3986,(R Z7091 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4921 u78 78),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u46 Z1942 46),Z5504,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6042,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4291,(R (R Z7484 u108 108) u116 116),(R u7 Z342 7)⟩,⟨Z1206,(R (R Z5004 u78 78) u102 102),Z1206,Z1206⟩,⟨Z2228,Z5644,Z2228,Z2228⟩,⟨(R u126 Z3195 126),Z6318,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4610,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5272 u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2432,(R Z5735 u102 102),Z2432,Z2432⟩,⟨Z3449,(R Z6584 u31 31),Z3449,Z3449⟩⟩,⟨⟨Z777,Z4808,Z777,Z777⟩,⟨Z1724,(R Z5389 u127 127),Z1724,Z1724⟩,⟨(R Z2665 u99 99),Z5829,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3690,(R Z6789 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R Z6866 u99 99),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),Z4844,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨Z2758,Z5860,Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4060 u78 78),(R Z7220 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z4950 u78 78),Z1079,Z1079⟩,⟨Z2038,(R (R Z5550 u106 106) u127 127),Z2038,Z2038⟩,⟨(R u121 Z2950 121),Z6118,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4434,(R (R Z7656 u31 31) u108 108),(R u1 Z405 1)⟩,⟨(R u57 Z1242 57),(R Z5027 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,(R Z5667 u106 106),Z2255,Z2255⟩,⟨Z3318,Z6398,Z3318,Z3318⟩⟩,⟨⟨(R u92 Z584 92),Z4722,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1495,(R Z5312 u127 127),Z1495,Z1495⟩,⟨Z2507,(R Z5759 u106 106),Z2507,Z2507⟩,⟨Z3530,(R Z6652 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R Z6892 u31 31),(R u65 Z28 65)⟩,⟨Z897,(R Z4865 u106 106),Z897,Z897⟩,⟨Z1836,(R Z5459 u102 102),Z1836,Z1836⟩,⟨Z2830,Z5968,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z302 7),(R Z4107 u78 78),(R Z7279 u108 108),(R u7 Z302 7)⟩,⟨Z1126,(R Z4971 u78 78),Z1126,Z1126⟩,⟨(R u57 Z2091 57),(R Z5586 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6188,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z452,(R (R Z4516 u102 102) u106 106),(R (R Z7783 u31 31) u108 108),Z452⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5050 u78 78) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2308,Z5699,Z2308,Z2308⟩,⟨Z3351,Z6450,Z3351,Z3351⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4748 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5353 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5778 u106 106) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3577,(R Z6702 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z6973 u31 31),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z4887,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,(R Z5487 u127 127),Z1897,Z1897⟩,⟨Z2864,Z6012,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z328 71),Z4240,(R Z7394 u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z4990 u78 78) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2154 46),(R Z5615 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3060 121),Z6252,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z503,(R Z4566 u106 106),(R (R Z7830 u99 99) u116 116),Z503⟩,⟨(R u92 Z1370 92),(R Z5237 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3413,Z6516,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z720 7),Z4790,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5373 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z5805,Z2626,Z2626⟩,⟨Z3642,Z6751,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4006 u102 102),(R (R Z7141 u31 31) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1030,(R (R Z4927 u78 78) u106 106),Z1030,Z1030⟩,⟨(R u7 Z1984 7),Z5515,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2912,Z6052,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z362 71),Z4322,(R Z7518 u108 108),(R u71 Z362 71)⟩,⟨Z1212,(R (R Z5008 u78 78) u102 102),Z1212,Z1212⟩,⟨(R Z2238 u108 108),(R Z5649 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3201 126),(R Z6342 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z548,Z4630,Z548,Z548⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5280,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5740 u102 102),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3472,(R (R Z6594 u31 31) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z783,(R Z4812 u127 127),Z783,Z783⟩,⟨Z1741,Z5398,Z1741,Z1741⟩,⟨Z2671,(R Z5837 u127 127),Z2671,Z2671⟩,⟨Z3706,(R Z6814 u108 108),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R Z6876 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4849 u102 102) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5436,Z1823,Z1823⟩,⟨Z2767,Z5864,Z2767,Z2767⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4079 u78 78) u102 102),(R Z7244 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4955 u78 78) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2061,Z5561,Z2061,Z2061⟩,⟨(R u121 Z2954 121),(R Z6142 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u106 106),(R (R Z7714 u99 99) u108 108),(R u65 Z424 65)⟩,⟨(R u57 Z1251 57),(R Z5036 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2259,(R (R Z5671 u106 106) u127 127),Z2259,Z2259⟩,⟨Z3322,(R Z6416 u31 31),Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4735 u78 78),Z599,Z599⟩,⟨(R u126 Z1530 126),(R Z5317 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2521 57),(R Z5763 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,Z6664,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z6896,(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z4869,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1844,(R Z5464 u106 106),Z1844,Z1844⟩,⟨Z2839,Z5980,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z306 7),(R Z4116 u78 78),(R Z7290 u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z4975 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2105,(R (R Z5598 u102 102) u106 106),Z2105,Z2105⟩,⟨(R u57 Z3022 57),Z6202,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z457,(R Z4530 u102 102),(R (R Z7796 u31 31) u116 116),Z457⟩,⟨(R u92 Z1325 92),(R (R Z5056 u78 78) u127 127),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R Z2342 u110 110),(R Z5704 u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3357,Z6472,Z3357,Z3357⟩⟩,⟨⟨Z654,(R Z4773 u102 102),Z654,Z654⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5358,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5782 u106 106) u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3593,Z6713,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R (R Z7007 u31 31) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),Z4892,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1919 u102 102),Z5495,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2875 u127 127),Z6020,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z334,Z4260,(R Z7430 u108 108),Z334⟩,⟨Z1182,(R Z4994 u78 78),Z1182,Z1182⟩,⟨Z2196,Z5626,Z2196,Z2196⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6286 u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4578 u106 106),(R (R Z7851 u108 108) u116 116),Z519⟩,⟨Z1378,(R Z5248 u106 106),Z1378,Z1378⟩,⟨Z2401,(R Z5723 u102 102),Z2401,Z2401⟩,⟨Z3425,(R Z6526 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z761,Z4796,Z761,Z761⟩,⟨(R u65 Z1692 65),(R Z5377 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2637,(R Z5810 u127 127),Z2637,Z2637⟩,⟨Z3649,(R Z6757 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4012 u106 106),(R (R Z7154 u99 99) u108 108),(R Z162 u20 20)⟩,⟨Z1046,(R (R Z4936 u78 78) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z5520 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2925 u116 116),Z6060,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4334,(R (R Z7537 u31 31) u116 116),(R u71 Z366 71)⟩,⟨(R u84 Z1219 84),(R (R Z5012 u78 78) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2243,(R Z5654 u102 102),Z2243,Z2243⟩,⟨(R u126 Z3208 126),Z6354,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z555,Z4651,Z555,Z555⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5287,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2461,(R Z5745 u102 102),Z2461,Z2461⟩,⟨Z3500,(R Z6602 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z804,Z4826,Z804,Z804⟩,⟨(R Z1761 u102 102),Z5406,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2678,Z5841,Z2678,Z2678⟩,⟨Z3719,(R Z6837 u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R Z6881 u116 116),(R u65 Z19 65)⟩,⟨Z873,(R Z4856 u102 102),Z873,Z873⟩,⟨Z1827,Z5440,Z1827,Z1827⟩,⟨(R u126 Z2803 126),(R Z5868 u127 127),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z268,(R (R Z4083 u78 78) u106 106),(R Z7262 u31 31),Z268⟩,⟨Z1107,(R Z4961 u78 78),Z1107,Z1107⟩,⟨Z2074,Z5577,Z2074,Z2074⟩,⟨(R u121 Z2958 121),(R Z6162 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4490,(R Z7729 u108 108),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R Z5041 u78 78) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2264,Z5682,Z2264,Z2264⟩,⟨Z3326,Z6432,Z3326,Z3326⟩⟩,⟨⟨Z606,(R Z4739 u78 78),Z606,Z606⟩,⟨(R u126 Z1544 126),Z5325,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),(R Z5769 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,Z6672,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z6900,(R u1 Z37 1)⟩,⟨Z932,Z4873,Z932,Z932⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5468 u106 106),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2848,(R Z5994 u31 31),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R Z4214 u106 106),(R Z7316 u108 108),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z4981 u78 78) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z5603 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z6224,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4539 u102 102),(R Z7808 u108 108),(R Z487 u78 78)⟩,⟨Z1341,(R Z5212 u106 106),Z1341,Z1341⟩,⟨Z2347,(R (R Z5708 u102 102) u106 106),Z2347,Z2347⟩,⟨Z3375,(R Z6488 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u46 Z661 46),Z4778,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u92 Z1637 92),(R (R Z5363 u102 102) u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2608 u116 116),(R Z5786 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3614,(R Z6727 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R Z7059 u31 31),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),Z4896,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,Z5499,Z1925,Z1925⟩,⟨Z2884,Z6030,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z338 7),(R Z4275 u106 106),(R (R Z7470 u99 99) u108 108),(R u7 Z338 7)⟩,⟨Z1198,(R Z5000 u78 78),Z1198,Z1198⟩,⟨Z2207,Z5639,Z2207,Z2207⟩,⟨(R (R Z3118 u108 108) u116 116),Z6300,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z535,Z4590,Z535,Z535⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5259 u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2420,(R Z5730 u102 102),Z2420,Z2420⟩,⟨Z3434,(R Z6570 u31 31),Z3434,Z3434⟩⟩,⟨⟨Z771,(R Z4803 u106 106),Z771,Z771⟩,⟨(R u65 Z1704 65),(R (R Z5381 u106 106) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),Z5818,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3665,Z6764,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4026,(R Z7169 u108 108),(R Z166 u20 20)⟩,⟨Z1067,(R (R Z4941 u78 78) u102 102),Z1067,Z1067⟩,⟨(R u7 Z1997 7),(R Z5538 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2929 u116 116),Z6078,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4358,(R Z7574 u108 108),(R u71 Z370 71)⟩,⟨Z1223,(R (R Z5016 u78 78) u106 106),Z1223,Z1223⟩,⟨Z2247,(R Z5658 u102 102),Z2247,Z2247⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6368 u31 31),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z564,Z4683,Z564,Z564⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5302 u127 127),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2488,(R Z5750 u102 102),Z2488,Z2488⟩,⟨Z3506,(R Z6632 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4835,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1770,(R Z5411 u127 127),Z1770,Z1770⟩,⟨(R Z2691 u20 20),Z5850,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3747,(R Z6853 u31 31),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z6861 u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z821 1),Z4840,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1790,(R Z5421 u106 106),Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),Z5857,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z189,(R Z4055 u78 78),(R Z7206 u31 31),Z189⟩,⟨Z1075,(R Z4946 u78 78),Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R Z5546 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6100,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4422,(R (R Z7614 u99 99) u108 108),(R u1 Z396 1)⟩,⟨Z1228,(R Z5022 u78 78),Z1228,Z1228⟩,⟨Z2252,(R Z5664 u106 106),Z2252,Z2252⟩,⟨(R u126 Z3305 126),(R Z6386 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u92 Z578 92),Z4699,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1481,Z5307,Z1481,Z1481⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5755 u106 106),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3524,(R (R Z6646 u99 99) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3823,Z6888,(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R Z4862 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R (R Z5454 u102 102) u106 106),Z1833,Z1833⟩,⟨Z2825,Z5956,Z2825,Z2825⟩⟩,⟨⟨(R Z296 u102 102),(R Z4099 u78 78),(R Z7275 u99 99),(R Z296 u102 102)⟩,⟨Z1123,(R Z4966 u78 78),Z1123,Z1123⟩,⟨(R Z2080 u102 102),Z5582,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2964 121),Z6176,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z446,(R Z4510 u127 127),(R (R Z7779 u31 31) u99 99),Z446⟩,⟨Z1282,(R (R Z5046 u78 78) u127 127),Z1282,Z1282⟩,⟨(R u46 Z2300 46),Z5695,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3335,(R Z6444 u116 116),Z3335,Z3335⟩⟩,⟨⟨Z625,(R Z4744 u78 78),Z625,Z625⟩,⟨(R Z1600 u79 79),Z5349,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2551 121),(R Z5775 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,(R (R Z6694 u108 108) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z6942 u108 108),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z4883,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1879,Z5479,Z1879,Z1879⟩,⟨Z2857,Z6006,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),Z4229,(R (R Z7379 u99 99) u108 108),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z4986 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2147 46),(R Z5611 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3048 121),Z6236,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4560 u106 106),(R (R Z7827 u99 99) u108 108),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5227,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z5713 u102 102) u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3388,(R Z6508 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),Z4786,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1649 92),(R Z5370 u102 102),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2619,Z5800,Z2619,Z2619⟩,⟨Z3620,(R Z6744 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3988,(R Z7114 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4922 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1947 u54 54),(R Z5507 u127 127),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6044,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4294,(R Z7485 u108 108),(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R (R Z5005 u78 78) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2234,Z5645,Z2234,Z2234⟩,⟨(R u126 Z3197 126),Z6328,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4614,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u92 Z1430 92),(R Z5275 u106 106),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5736 u102 102),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3469,(R (R Z6586 u31 31) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z779,Z4809,Z779,Z779⟩,⟨Z1726,Z5395,Z1726,Z1726⟩,⟨Z2667,(R Z5831 u127 127),Z2667,Z2667⟩,⟨Z3691,Z6790,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R (R Z6867 u99 99) u116 116),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4845,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,Z5429,Z1820,Z1820⟩,⟨Z2761,(R Z5861 u127 127),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4068 u78 78),(R Z7223 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z4951 u78 78) u127 127),Z1082,Z1082⟩,⟨Z2052,Z5551,Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z6122,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4440,(R (R Z7669 u99 99) u108 108),(R u65 Z415 65)⟩,⟨(R u57 Z1245 57),(R Z5031 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,(R Z5668 u106 106),Z2256,Z2256⟩,⟨Z3319,Z6400,Z3319,Z3319⟩⟩,⟨⟨(R u92 Z586 92),(R Z4726 u127 127),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1496,Z5313,Z1496,Z1496⟩,⟨(R u57 Z2509 57),(R (R Z5760 u106 106) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z6656,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,Z6893,(R u65 Z29 65)⟩,⟨(R u84 Z901 84),(R Z4866 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1837,(R Z5460 u102 102),Z1837,Z1837⟩,⟨Z2833,Z5970,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z303 7),(R Z4109 u78 78),Z7284,(R u7 Z303 7)⟩,⟨Z1127,(R Z4972 u78 78),Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R Z5588 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3019 57),Z6190,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z453,(R Z4518 u102 102),(R (R Z7791 u31 31) u108 108),Z453⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5052 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z5700,Z2310,Z2310⟩,⟨Z3352,Z6452,Z3352,Z3352⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4749 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5354,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5779 u106 106),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3579,Z6708,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z6978 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z4888 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1911,Z5488,Z1911,Z1911⟩,⟨(R Z2872 u127 127),(R Z6014 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4241,(R Z7407 u108 108),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z4991 u78 78) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2160 u58 58),(R (R Z5616 u106 106) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3069 u127 127),(R Z6260 u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z512,(R Z4567 u106 106),(R (R Z7832 u99 99) u116 116),Z512⟩,⟨(R u92 Z1372 92),Z5241,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5718 u102 102),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3417,(R Z6518 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z723 7),Z4791,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5374 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R Z5806 u127 127),Z2629,Z2629⟩,⟨Z3644,Z6753,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4009 u106 106),(R (R Z7143 u31 31) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R Z4931 u78 78),Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5517,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6054,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),(R Z4326 u102 102),(R (R Z7532 u31 31) u99 99),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R (R Z5009 u78 78) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5651 u127 127),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 Z3203 126),(R Z6344 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,Z4632,Z550,Z550⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5282,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2454,(R Z5741 u102 102),Z2454,Z2454⟩,⟨Z3489,(R (R Z6596 u31 31) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z784,(R Z4815 u102 102),Z784,Z784⟩,⟨Z1754,Z5400,Z1754,Z1754⟩,⟨Z2672,Z5838,Z2672,Z2672⟩,⟨Z3708,(R Z6825 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3800,(R Z6878 u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4850 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z5437,Z1824,Z1824⟩,⟨Z2769,(R Z5865 u127 127),Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4080 u78 78) u102 102),Z7247,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z4956 u78 78) u106 106),Z1103,Z1103⟩,⟨Z2062,(R Z5565 u127 127),Z2062,Z2062⟩,⟨(R u121 Z2955 121),Z6146,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4476 u106 106),(R (R Z7716 u99 99) u116 116),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R Z5037 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2260,Z5672,Z2260,Z2260⟩,⟨Z3323,(R Z6422 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z602,(R Z4736 u78 78),Z602,Z602⟩,⟨(R u126 Z1533 126),Z5319,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2535 121),(R Z5766 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z6666 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z6897 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z4870,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1857,(R Z5465 u106 106),Z1857,Z1857⟩,⟨Z2840,Z5984,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z308 7),Z4206,(R Z7292 u116 116),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z4977 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5600 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R Z6208 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,(R Z4531 u102 102),(R Z7798 u99 99),Z459⟩,⟨(R u92 Z1326 92),(R Z5198 u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2344 u110 110),Z5705,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3359,Z6476,Z3359,Z3359⟩⟩,⟨⟨(R u46 Z656 46),(R Z4774 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5360,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2596,(R Z5783 u106 106),Z2596,Z2596⟩,⟨Z3594,Z6715,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R (R Z7032 u108 108) u116 116),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4893 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1920 u102 102),Z5496,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2876 u127 127),(R Z6022 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4266,(R Z7440 u108 108),(R u7 Z335 7)⟩,⟨Z1184,(R Z4996 u78 78),Z1184,Z1184⟩,⟨Z2198,(R Z5631 u127 127),Z2198,Z2198⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6288 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z522,(R Z4582 u106 106),Z522,Z522⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨Z2407,(R (R Z5724 u102 102) u127 127),Z2407,Z2407⟩,⟨Z3427,(R Z6528 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z764,Z4797,Z764,Z764⟩,⟨(R u65 Z1694 65),(R Z5378 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z5811,Z2652,Z2652⟩,⟨Z3651,(R Z6760 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,Z4014,(R (R Z7156 u99 99) u116 116),Z163⟩,⟨Z1049,(R Z4937 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R (R Z5532 u102 102) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2926 u116 116),(R Z6068 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4340,(R (R Z7548 u99 99) u108 108),(R u71 Z367 71)⟩,⟨(R u84 Z1220 84),(R (R Z5013 u78 78) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2244,(R Z5655 u102 102),Z2244,Z2244⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6356,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z557,Z4666,Z557,Z557⟩,⟨(R u92 Z1443 92),Z5288,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2463,(R (R Z5746 u102 102) u127 127),Z2463,Z2463⟩,⟨Z3501,(R Z6614 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4828 u106 106),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨(R Z1762 u106 106),(R Z5407 u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z5842 u127 127),Z2680,Z2680⟩,⟨Z3722,(R Z6848 u31 31),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,Z6884,(R u65 Z20 65)⟩,⟨Z881,(R (R Z4858 u102 102) u127 127),Z881,Z881⟩,⟨Z1828,Z5441,Z1828,Z1828⟩,⟨(R u126 Z2807 126),Z5869,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z269,(R (R Z4084 u78 78) u106 106),(R (R Z7263 u31 31) u116 116),Z269⟩,⟨Z1110,(R Z4962 u78 78),Z1110,Z1110⟩,⟨Z2075,Z5578,Z2075,Z2075⟩,⟨(R u121 Z2959 121),(R Z6164 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z436,Z4494,(R (R Z7769 u31 31) u99 99),Z436⟩,⟨(R u121 Z1274 121),(R Z5042 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2266,Z5691,Z2266,Z2266⟩,⟨Z3327,(R Z6434 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z609,(R (R Z4740 u78 78) u102 102),Z609,Z609⟩,⟨(R Z1547 u78 78),(R Z5330 u106 106),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2544 121),(R Z5771 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3564,Z6680,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R Z6913 u108 108),(R u1 Z38 1)⟩,⟨Z935,Z4874,Z935,Z935⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z5469 u106 106),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2850,(R Z5996 u31 31),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z317 7),Z4217,(R Z7339 u108 108),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z4982 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5604 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z6226 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4542 u102 102),(R Z7810 u116 116),(R (R Z488 u78 78) u106 106)⟩,⟨Z1355,Z5218,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5709 u102 102) u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3382,Z6490,Z3382,Z3382⟩⟩,⟨⟨Z663,Z4781,Z663,Z663⟩,⟨(R u92 Z1638 92),(R Z5366 u102 102),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2610 u116 116),(R (R Z5787 u106 106) u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3615,Z6731,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u78 78),(R Z7064 u108 108),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4897 u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u46 Z1926 46),Z5500,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2885,Z6032,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z339 7),(R Z4276 u106 106),(R (R Z7472 u99 99) u116 116),(R u7 Z339 7)⟩,⟨Z1202,(R (R Z5001 u78 78) u127 127),Z1202,Z1202⟩,⟨Z2210,Z5640,Z2210,Z2210⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6304,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4594,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5267 u102 102) u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2423,(R (R Z5731 u102 102) u127 127),Z2423,Z2423⟩,⟨Z3443,(R Z6572 u31 31),Z3443,Z3443⟩⟩,⟨⟨Z773,Z4804,Z773,Z773⟩,⟨Z1712,Z5384,Z1712,Z1712⟩,⟨(R (R Z2662 u99 99) u116 116),Z5819,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3670,(R Z6772 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4034,(R Z7184 u108 108),(R u84 Z181 84)⟩,⟨Z1070,(R (R Z4942 u78 78) u106 106),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R Z5539 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2930 u116 116),Z6084,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z386,Z4362,(R (R Z7598 u31 31) u99 99),Z386⟩,⟨Z1224,(R (R Z5017 u78 78) u106 106),Z1224,Z1224⟩,⟨Z2248,(R Z5660 u102 102),Z2248,Z2248⟩,⟨(R u126 Z3301 126),(R Z6374 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z571 u28 28),Z4686,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5303,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2489,(R (R Z5751 u102 102) u127 127),Z2489,Z2489⟩,⟨Z3517,(R Z6634 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R Z809 u79 79),Z4836,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1773,Z5412,Z1773,Z1773⟩,⟨Z2719,(R Z5852 u127 127),Z2719,Z2719⟩,⟨Z3752,(R (R Z6854 u31 31) u116 116),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R Z6864 u99 99),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4842,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5423,Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),Z5858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4056 u78 78),(R Z7211 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z4947 u78 78),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5548 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6110,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4426 u102 102),(R (R Z7616 u99 99) u116 116),(R u1 Z398 1)⟩,⟨Z1232,(R Z5023 u78 78),Z1232,Z1232⟩,⟨Z2253,(R Z5665 u106 106),Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R Z6394 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u92 Z580 92),(R Z4706 u127 127),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1485,Z5310,Z1485,Z1485⟩,⟨(R Z2504 u110 110),(R Z5756 u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3527,(R (R Z6648 u99 99) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,Z6889,(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z4863 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,(R Z5456 u102 102),Z1834,Z1834⟩,⟨Z2826,Z5958,Z2826,Z2826⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4102 u78 78),(R (R Z7276 u99 99) u116 116),(R (R Z297 u78 78) u102 102)⟩,⟨Z1124,(R (R Z4968 u78 78) u102 102),Z1124,Z1124⟩,⟨Z2083,(R Z5583 u127 127),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6178,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z447,(R (R Z4514 u102 102) u106 106),(R (R (R Z7780 u31 31) u99 99) u116 116),Z447⟩,⟨Z1288,(R Z5048 u78 78),Z1288,Z1288⟩,⟨(R u46 Z2302 46),Z5696,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3339,Z6446,Z3339,Z3339⟩⟩,⟨⟨Z644,(R Z4745 u78 78),Z644,Z644⟩,⟨(R (R Z1602 u79 79) u127 127),Z5350,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2560,(R Z5776 u106 106),Z2560,Z2560⟩,⟨Z3574,(R Z6698 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z6955 u108 108),(R u1 Z44 1)⟩,⟨Z943,Z4884,Z943,Z943⟩,⟨Z1893,(R Z5480 u127 127),Z1893,Z1893⟩,⟨Z2858,Z6008,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z325 71),Z4234,(R Z7384 u108 108),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z4988 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2149 46),(R Z5613 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3058 121),Z6244,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4562 u106 106),(R (R (R Z7828 u99 99) u108 108) u116 116),Z493⟩,⟨(R Z1365 u28 28),Z5230,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5714 u102 102) u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3390,Z6510,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z714 7),Z4787,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,(R Z5371 u102 102),Z1656,Z1656⟩,⟨Z2620,Z5802,Z2620,Z2620⟩,⟨Z3633,(R Z6746 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,(R Z7124 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4925 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,(R Z5510 u102 102),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),Z6046,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4302,(R Z7488 u116 116),(R u7 Z344 7)⟩,⟨(R Z1208 u20 20),(R (R Z5006 u78 78) u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5647,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3199 126),Z6332,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z546,(R Z4618 u127 127),Z546,Z546⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5276 u106 106) u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5737 u102 102) u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3470,(R (R Z6588 u31 31) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z780,Z4810,Z780,Z780⟩,⟨Z1729,(R Z5396 u127 127),Z1729,Z1729⟩,⟨Z2668,Z5832,Z2668,Z2668⟩,⟨Z3696,(R Z6791 u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R Z6870 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4847,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5432 u102 102),Z1821,Z1821⟩,⟨Z2764,(R Z5862 u127 127),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4072 u78 78),Z7224,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z4952 u78 78),Z1088,Z1088⟩,⟨Z2053,Z5556,Z2053,Z2053⟩,⟨(R u121 Z2952 121),Z6126,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4460,(R (R Z7701 u31 31) u108 108),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5034 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,(R Z5669 u106 106),Z2257,Z2257⟩,⟨Z3320,Z6404,Z3320,Z3320⟩⟩,⟨⟨(R u92 Z589 92),(R Z4730 u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1498,Z5314,Z1498,Z1498⟩,⟨(R u57 Z2512 57),(R Z5761 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z6658 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R Z6894 u99 99),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R (R Z4867 u106 106) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1838,(R Z5461 u102 102),Z1838,Z1838⟩,⟨Z2834,Z5972,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z304 7),(R Z4112 u78 78),(R (R Z7288 u108 108) u116 116),(R u7 Z304 7)⟩,⟨Z1128,(R Z4973 u78 78),Z1128,Z1128⟩,⟨(R u57 Z2099 57),Z5589,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3020 57),Z6192,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z454,(R Z4524 u102 102),(R (R (R Z7792 u31 31) u108 108) u116 116),Z454⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5054 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2336,Z5702,Z2336,Z2336⟩,⟨Z3353,(R Z6460 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4750 u78 78) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1606,Z5355,Z1606,Z1606⟩,⟨(R Z2584 u58 58),(R Z5780 u106 106),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3589,(R Z6710 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R Z6988 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z4889,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1914,Z5489,Z1914,Z1914⟩,⟨(R Z2873 u127 127),(R Z6016 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4246,(R Z7419 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R (R Z4992 u78 78) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z5619,Z2189,Z2189⟩,⟨Z3071,Z6272,Z3071,Z3071⟩⟩,⟨⟨Z514,(R Z4570 u106 106),(R (R Z7844 u108 108) u116 116),Z514⟩,⟨(R u92 Z1373 92),Z5244,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5719 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3422,(R Z6520 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z758,Z4793,Z758,Z758⟩,⟨(R u1 Z1668 1),(R Z5375 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2631,Z5808,Z2631,Z2631⟩,⟨Z3645,(R Z6755 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u106 106),(R Z7145 u99 99),Z141⟩,⟨Z1038,(R Z4932 u78 78),Z1038,Z1038⟩,⟨(R u7 Z1987 7),Z5518,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,Z6056,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),(R Z4330 u106 106),(R (R Z7535 u31 31) u108 108),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),(R (R Z5010 u78 78) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5652 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 Z3204 126),Z6348,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z551,Z4640,Z551,Z551⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5283,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u46 Z2458 46),(R Z5743 u102 102),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3491,(R Z6598 u31 31),Z3491,Z3491⟩⟩,⟨⟨Z802,(R Z4816 u106 106),Z802,Z802⟩,⟨(R (R Z1759 u102 102) u106 106),Z5403,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2674,Z5839,Z2674,Z2674⟩,⟨Z3715,(R Z6832 u99 99),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R (R Z6879 u108 108) u116 116),(R u1 Z17 1)⟩,⟨Z864,(R Z4853 u102 102),Z864,Z864⟩,⟨Z1825,Z5438,Z1825,Z1825⟩,⟨Z2770,Z5866,Z2770,Z2770⟩⟩,⟨⟨Z247,(R (R Z4081 u78 78) u106 106),(R (R Z7258 u31 31) u99 99),Z247⟩,⟨Z1104,(R Z4959 u78 78),Z1104,Z1104⟩,⟨Z2064,Z5574,Z2064,Z2064⟩,⟨(R u121 Z2956 121),Z6150,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4478,(R Z7717 u99 99),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5039 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2261,Z5673,Z2261,Z2261⟩,⟨Z3324,(R Z6424 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z603,(R Z4737 u78 78),Z603,Z603⟩,⟨(R u126 Z1535 126),Z5321,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2538 121),(R (R Z5767 u106 106) u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,(R Z6668 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z6898,Z35⟩,⟨Z915,Z4871,Z915,Z915⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R Z5466 u106 106),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨Z2842,Z5986,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z314 7),(R Z4210 u102 102),(R Z7298 u31 31),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z4978 u78 78) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5601 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),Z6212,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z460,(R Z4534 u102 102),(R (R Z7799 u99 99) u108 108),Z460⟩,⟨(R u92 Z1328 92),Z5206,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2345 u110 110),(R Z5706 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3372,Z6484,Z3372,Z3372⟩⟩,⟨⟨Z657,Z4775,Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5361,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2605,(R Z5784 u106 106),Z2605,Z2605⟩,⟨Z3596,Z6716,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,Z7038,(R u65 Z68 65)⟩,⟨(R u84 Z999 84),Z4894,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1921 u102 102),Z5497,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2877 u127 127),(R Z6024 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4271 u102 102),(R (R Z7457 u31 31) u108 108),(R u7 Z336 7)⟩,⟨Z1196,(R Z4997 u78 78),Z1196,Z1196⟩,⟨Z2200,Z5632,Z2200,Z2200⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6292,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z523,(R Z4584 u106 106),Z523,Z523⟩,⟨Z1385,(R Z5257 u127 127),Z1385,Z1385⟩,⟨Z2409,(R Z5725 u102 102),Z2409,Z2409⟩,⟨Z3428,Z6530,Z3428,Z3428⟩⟩,⟨⟨Z769,(R Z4798 u127 127),Z769,Z769⟩,⟨(R u65 Z1695 65),(R Z5379 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z5812,Z2657,Z2657⟩,⟨Z3660,Z6761,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4022,(R Z7159 u108 108),(R Z164 u20 20)⟩,⟨Z1058,(R Z4939 u78 78),Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R Z5535 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2927 u116 116),(R Z6074 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4345,(R (R Z7550 u99 99) u116 116),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),(R (R Z5014 u78 78) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2245,(R Z5656 u102 102),Z2245,Z2245⟩,⟨(R (R Z3232 u61 61) u64 64),Z6358,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z559,Z4681,Z559,Z559⟩,⟨Z1447,Z5296,Z1447,Z1447⟩,⟨(R u46 Z2467 46),(R Z5747 u102 102),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3503,(R Z6622 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4829,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5409,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2683,Z5843,Z2683,Z2683⟩,⟨Z3729,(R (R Z6849 u31 31) u99 99),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,Z6885,(R u65 Z21 65)⟩,⟨Z882,(R Z4859 u106 106),Z882,Z882⟩,⟨Z1829,(R Z5442 u127 127),Z1829,Z1829⟩,⟨(R u126 Z2809 126),(R Z5871 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z270,(R Z4086 u78 78),(R Z7264 u31 31),Z270⟩,⟨Z1113,(R Z4963 u78 78),Z1113,Z1113⟩,⟨Z2076,Z5579,Z2076,Z2076⟩,⟨(R u121 Z2961 121),Z6166,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4498,(R (R Z7772 u31 31) u108 108),Z440⟩,⟨(R u121 Z1277 121),(R Z5043 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z5692 u127 127),Z2295,Z2295⟩,⟨Z3328,(R Z6436 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z615,(R (R Z4741 u78 78) u106 106),Z615,Z615⟩,⟨Z1580,(R Z5342 u106 106),Z1580,Z1580⟩,⟨(R u121 Z2547 121),(R Z5772 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z6682 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z6923 u31 31),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z4875 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5470 u106 106),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2852,Z5998,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z318 71),Z4218,(R Z7349 u108 108),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R Z4983 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R Z5608 u106 106),Z2140,Z2140⟩,⟨(R u57 Z3034 57),(R Z6228 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4543 u102 102),(R (R Z7813 u108 108) u116 116),(R (R Z489 u78 78) u106 106)⟩,⟨Z1361,Z5219,Z1361,Z1361⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5710 u102 102) u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3384,Z6492,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z665 46),Z4782,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1640,(R Z5367 u102 102),Z1640,Z1640⟩,⟨Z2611,(R (R Z5788 u106 106) u127 127),Z2611,Z2611⟩,⟨Z3616,Z6733,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,(R Z3976 u78 78),(R Z7073 u31 31),Z88⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4898,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1928,Z5501,Z1928,Z1928⟩,⟨Z2888,Z6038,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),Z4278,(R Z7475 u108 108),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5002 u78 78) u102 102) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,(R Z5642 u127 127),Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6308,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z541 u79 79),Z4602,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u92 Z1427 92),(R Z5268 u106 106),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2428,(R Z5732 u102 102),Z2428,Z2428⟩,⟨Z3445,(R (R Z6576 u31 31) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z774,Z4806,Z774,Z774⟩,⟨Z1715,Z5387,Z1715,Z1715⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5822 u127 127),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3672,(R Z6775 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4038,(R Z7193 u31 31),(R u84 Z183 84)⟩,⟨Z1072,(R Z4943 u78 78),Z1072,Z1072⟩,⟨(R u71 Z2012 71),(R (R Z5541 u102 102) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),(R Z6086 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4366 u127 127),(R (R Z7601 u31 31) u108 108),Z387⟩,⟨(R u84 Z1225 84),(R (R Z5018 u78 78) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2249,(R Z5661 u102 102),Z2249,Z2249⟩,⟨(R u126 Z3302 126),(R Z6376 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z574,(R Z4690 u127 127),Z574,Z574⟩,⟨(R (R Z1472 u30 30) u61 61),Z5304,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2500,(R (R Z5752 u102 102) u127 127),Z2500,Z2500⟩,⟨Z3519,(R Z6636 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z811,(R Z4837 u127 127),Z811,Z811⟩,⟨Z1787,(R Z5414 u127 127),Z1787,Z1787⟩,⟨Z2735,Z5854,Z2735,Z2735⟩,⟨Z3754,(R Z6856 u99 99),Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30545 ok30545)
