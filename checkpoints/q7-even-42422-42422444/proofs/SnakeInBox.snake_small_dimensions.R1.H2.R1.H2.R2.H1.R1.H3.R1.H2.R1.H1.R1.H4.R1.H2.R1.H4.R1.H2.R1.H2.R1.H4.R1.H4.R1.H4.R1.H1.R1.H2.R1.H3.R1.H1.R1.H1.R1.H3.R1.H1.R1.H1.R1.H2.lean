import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27778 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469851164) (lf 155653) (lf 155653)) (node (lf 33538393350187) (lf 100062672404534) (lf 33538393350187) (lf 33538393350187)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 8781442906086034505770) (lf 2039929) (lf 2039929))) (node (node (lf 1216014782356914186) (lf 100064014286888) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 4228309031) (lf 14362165334) (lf 4228309031) (lf 4228309031)) (node (lf 1826911) (lf 1130512370872401982) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8191327257303536304202) (lf 3244303) (lf 3244303))) (node (node (lf 14563860617) (lf 9150395803058917769260) (lf 14563860617) (lf 14563860617)) (node (lf 1613893) (lf 1008922871206723668) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7969786150348663422988) (lf 57731273252903) (lf 57731273252903)) (lf 3293511)) (node (node (lf 11208532131) (lf 126455917625396) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1035953267077333092) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 7010483408616565243930) (lf 16175194343) (lf 16175194343)) (lf 3375481))) (node (node (node (lf 106663500726404) (lf 8486457122796149047324) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 15033172026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769429) (lf 1130512368456482842) (lf 66526963769429) (lf 66526963769429)) (node (lf 892989) (lf 7969849220534656024624) (lf 892989) (lf 892989))) (node (node (lf 5570224147) (lf 16107044904) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220062870) (lf 15033417824) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827030) (lf 1130525565817438282) (lf 1827030) (lf 1827030)) (lf 3490077)) (node (node (lf 85232590957988797898440714) (lf 117659287601196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15369543813) (lf 1080980466318524500) (lf 15369543813) (lf 15369543813)) (node (lf 57731273498665) (lf 792714903646765076) (lf 57731273498665) (lf 57731273498665)) (lf 3359063)) (node (node (lf 125905692565667) (lf 963869283418030132) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 138000521404464) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837104) (lf 1071941381092343834) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1035913684658733084) (lf 11074183301) (lf 11074183301)) (node (lf 1369121227708629008) (lf 123153758814266) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16711885013) (lf 1130507971080994852) (lf 16711885013) (lf 16711885013)) (node (lf 69826438225983) (lf 972874283515314224) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12147925139) (lf 1035945568885194792) (lf 12147925139) (lf 12147925139)) (node (lf 94905178115550791936065562) (lf 954875277229064268) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9445746397716005191840) (lf 6124994647185017716744) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440941)) (node (node (lf 121506840682651) (lf 9150539918246993887276) (lf 121506840682651) (lf 121506840682651)) (node (lf 126458200121538) (lf 1035945570495938646) (lf 126458200121538) (lf 126458200121538)) (node (lf 109412288176133265261609002) (lf 720658410730946582) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3440993)) (node (node (lf 1324114369164148775) (lf 918834384642457654) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 6107603027) (lf 1130514566271811592) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7969903254934091546656) (lf 2023635) (lf 2023635)) (lf 1026906483658653724))) (node (node (node (lf 42334217805837) (lf 954862082686615592) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 13691076684) (lf 1482805) (lf 1482805)) (node (lf 6510321755) (lf 1130511270018580522) (lf 6510321755) (lf 6510321755)) (node (lf 3350935) (lf 8191327250706466537534) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 1080990361923141672) (lf 1237015) (lf 1237015)) (node (lf 1432213954964701214) (lf 8855446073854818779212) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 59930162274341) (lf 909801896888844296) (lf 59930162274341) (lf 59930162274341)) (lf 3473723)) (node (node (lf 6375596055) (lf 7822239241346715402292) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 131948912394330) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 7969849206241004863510) (lf 15906676941) (lf 15906676941)) (lf 3457387)) (node (node (lf 26940786647049) (lf 136351656640566) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400632900) (lf 137998105182220) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007221) (lf 972867686445547556) (lf 2007221) (lf 2007221)) (lf 9150395794262824747036)))) (node (node (node (node (lf 286731) (lf 7822338307344378200092) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 1026920777712959542) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976631495) (lf 1130512368188047382) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466164312) (lf 7969885246033140170794) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5435957261) (lf 7114014760) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 15033172058) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034719) (lf 138001460822078) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195157) (lf 1071975465952673872) (lf 3195157) (lf 3195157))) (node (node (lf 87970997764232) (lf 8412535047308448284716) (lf 87970997764232) (lf 87970997764232)) (node (lf 11953940565910645915652) (lf 8412724220483030745172) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798918) (lf 891789699013197836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342667)) (node (node (lf 12013854883) (lf 12080627764) (lf 12013854883) (lf 12013854883)) (node (lf 130305886871749) (lf 1117018060370149476) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946257) (lf 765696606027989018) (lf 62129856946257) (lf 62129856946257)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 954848891365916700) (lf 2483101701) (lf 2483101701)) (node (lf 1450155) (lf 16107044922) (lf 1450155) (lf 1450155)) (node (lf 136903762043093) (lf 137999044902938) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056429) (lf 7969876242132420296752) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 1008918473160097832) (lf 14161191059) (lf 14161191059)) (node (lf 8120623145) (lf 136354743648356) (lf 8120623145) (lf 8120623145)) (node (lf 53332690018337) (lf 138003608223824) (lf 53332690018337) (lf 53332690018337)) (lf 3244321)) (node (node (lf 10470252690) (lf 126455380754476) (lf 10470252690) (lf 10470252690)) (node (lf 125908377182341) (lf 1117009264277127252) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 891794095449096212) (lf 66528037642341) (lf 66528037642341)) (lf 3359067)) (node (node (lf 125905692565637) (lf 98964502954036) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 138004682154094) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 792721500716531744) (lf 974947) (lf 974947)) (lf 3506559))) (node (node (node (lf 1122313) (lf 810742494416699432) (lf 1122313) (lf 1122313)) (node (lf 1369155862660448272) (lf 1080990361923141690) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 2040025) (lf 1130496976098770982) (lf 2040025) (lf 2040025)) (node (lf 17249018097) (lf 1071953475720249392) (lf 17249018097) (lf 17249018097))) (node (node (lf 117110136283283) (lf 126450683035688) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094124061) (lf 8855392030659290234956) (lf 4094124061) (lf 4094124061)) (node (lf 1859683) (lf 7969732104954111623176) (lf 1859683) (lf 1859683)) (lf 3309873)) (node (node (lf 8117414157133615939732) (lf 1080958476085837868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14564237449) (lf 1080981566769725526) (lf 14564237449) (lf 14564237449)) (node (lf 7315742821) (lf 8191102048734865047574) (lf 7315742821) (lf 7315742821)) (lf 3391845)) (node (node (lf 15503646887) (lf 100062672142390) (lf 15503646887) (lf 15503646887)) (node (lf 6107586579) (lf 137997836943368) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 972865487422292000) (lf 2056371) (lf 2056371)) (lf 6641602571436743295004))) (node (node (node (lf 95118293049477) (lf 98964502642728) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074901) (lf 117661971955796) (lf 4094074901) (lf 4094074901)) (node (lf 6510321749) (lf 1130522265135022122) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 1071964470836527172) (lf 3383707) (lf 3383707))) (node (node (lf 1252047979033116695) (lf 136347495776296) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 6272568601973985820684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244351)) (node (node (lf 1297054836638056464) (lf 8855256909476329340980) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13691871426) (lf 136347898544218) (lf 13691871426) (lf 13691871426)) (node (lf 62129856929895) (lf 7969885235038023893014) (lf 62129856929895) (lf 62129856929895)) (lf 3375473)) (node (node (lf 7046832169) (lf 8265060179407863906358) (lf 7046832169) (lf 7046832169)) (node (lf 117112149942421) (lf 1130488178797658132) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 7969849215037097885734) (lf 8121147479) (lf 8121147479)) (lf 819740900128636956)))) (node (node (node (node (lf 548899) (lf 8486421093999130017820) (lf 548899) (lf 548899)) (node (lf 90673421238059478307602444) (lf 1035927978309894198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076798002144061571222) (lf 1130534358420930582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437720) (lf 909820590197129258) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3288604689) (lf 13690830888) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 16107044954) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 1130525565414785092) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 8781650096957661364312) (lf 3227927) (lf 3227927))) (node (node (lf 118757994446984) (lf 11543199788) (lf 118757994446984) (lf 118757994446984)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 1071933684510752780) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 8855355988668131672116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 990904631520952460) (lf 1117019159881777254) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695761) (lf 7969849208440028119066) (lf 62129722695761) (lf 62129722695761)) (lf 3375485))) (node (node (node (lf 4630683653) (lf 8486511165991677591580) (lf 4630683653) (lf 4630683653)) (node (lf 1400999) (lf 1026932871938015290) (lf 1400999) (lf 1400999)) (node (lf 15101272279) (lf 1130500274231050272) (lf 15101272279) (lf 15101272279)) (node (lf 2105565) (lf 909823887121399856) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 963886874261880872) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399019) (lf 136354877866086) (lf 34638710399019) (lf 34638710399019)) (node (lf 12986944728738600517712) (lf 138003205652568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211559)) (node (node (lf 18143888236557) (lf 11543756844) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468220762757849154) (lf 8412724221582542372950) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13282160193960349040680) (lf 1071938082557263892) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490139)) (node (node (lf 1026915284114751620) (lf 8855464075059188760628) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192781) (lf 1130488177992351752) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 855771895499833376) (lf 811091) (lf 811091)) (lf 126452293746699))) (node (node (node (lf 145138219352073) (lf 918828887084204072) (lf 145138219352073) (lf 145138219352073)) (node (lf 3691421747) (lf 1117024657037197370) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 1130512369261789222) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 891817186803892286) (lf 3162371) (lf 3162371))) (node (node (lf 12147925125) (lf 8456454184) (lf 12147925125) (lf 12147925125)) (node (lf 12685058221) (lf 1008918473160212556) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 7969741112153366380552) (lf 15504023779) (lf 15504023779)) (lf 3424567)) (node (node (lf 2214846491) (lf 8855464070661142249516) (lf 2214846491) (lf 2214846491)) (node (lf 118760544960648) (lf 1080987063388209242) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584194637) (lf 765694407004733462) (lf 7584194637) (lf 7584194637)) (lf 3359079)) (node (node (lf 57727112241189) (lf 116560447045686) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134467) (lf 1130494775330652172) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 7969741127546529169444) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9150359765465805717532))) (node (node (node (lf 94568470126724) (lf 954863182198259752) (lf 94568470126724) (lf 94568470126724)) (node (lf 99517816152213) (lf 126458065109076) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820701) (lf 1130507971886301232) (lf 6241820701) (lf 6241820701)) (node (lf 3260681) (lf 108858631127110) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 136347898544168) (lf 14429905047) (lf 14429905047)) (node (lf 13356277955) (lf 1080976068272013388) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 7969714092754625363980) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567)) (node (node (lf 15100813469) (lf 1080962874132086836) (lf 15100813469) (lf 15100813469)) (node (lf 1663170) (lf 1026943868799320160) (lf 1663170) (lf 1663170)) (node (lf 69826572574799) (lf 909809595080851478) (lf 69826572574799) (lf 69826572574799)) (lf 3482023)) (node (node (lf 58827831877675) (lf 8412670160794827784246) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002017000365523092) (lf 1130507970007253012) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 909818391173873702) (lf 8523800631) (lf 8523800631)) (lf 918820090991296540)))) (node (node (node (node (lf 1597573) (lf 918820094346887196) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 13690830906) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 8781623050071129653290) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 15033172008) (lf 1543675923) (lf 1543675923)) (node (lf 855784546461073558) (lf 126458870415456) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15034212566) (lf 1130525565549002822) (lf 15034212566) (lf 15034212566)) (lf 3162395)) (node (node (lf 50031738740763) (lf 1035922479140782124) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369609413) (lf 1026937271729553492) (lf 15369609413) (lf 15369609413)) (node (lf 1108012517094375590) (lf 7010510426915794632724) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391829)) (node (node (lf 55528894308389) (lf 9150539922645040398388) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062970472097415308) (lf 137998105485324) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577312605488510795824) (lf 999883785980477466) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3473789))) (node (node (node (lf 11074084997) (lf 9150611967044938924060) (lf 11074084997) (lf 11074084997)) (node (lf 1958055) (lf 126450683035706) (lf 1958055) (lf 1958055)) (node (lf 15101272277) (lf 1130525562998865952) (lf 15101272277) (lf 15101272277)) (node (lf 1941693) (lf 972874282441506864) (lf 1941693) (lf 1941693))) (node (node (lf 46732801187861) (lf 1117009263874179112) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115739) (lf 1032298) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025179297) (lf 1130534363252768862) (lf 123710025179297) (lf 123710025179297)) (lf 3162411)) (node (node (lf 85837127663781805736230924) (lf 918828889097732140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430036163) (lf 9150611998930776129622) (lf 14430036163) (lf 14430036163)) (node (lf 61030076801099) (lf 7010456384819777716246) (lf 61030076801099) (lf 61030076801099)) (lf 3277151)) (node (node (lf 56627600613411) (lf 1116991671688314932) (lf 56627600613411) (lf 56627600613411)) (node (lf 12396716473473078771728) (lf 1130496974085505032) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056437) (lf 8781505950983259668512) (lf 2056437) (lf 2056437)) (lf 10469310492))) (node (node (node (lf 352267) (lf 94566456066088) (lf 352267) (lf 352267)) (node (lf 12148170915) (lf 13690945612) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825608357357961242) (lf 137999850209318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3252619) (lf 972881979022901310) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 125351439925288) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 112158642487372) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 792708308187611144) (lf 15504007331) (lf 15504007331)) (lf 3309881)) (node (node (lf 2080595991) (lf 1080958476085968940) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 125352782102618) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315497005) (lf 8191147084731138834454) (lf 7315497005) (lf 7315497005)) (lf 3309929)) (node (node (lf 2751782921) (lf 125356540198966) (lf 2751782921) (lf 2751782921)) (node (lf 48933972369477) (lf 1130500272888872972) (lf 48933972369477) (lf 48933972369477)) (node (lf 958517) (lf 7010555471708161441828) (lf 958517) (lf 958517)) (lf 810733700873879580))) (node (node (node (lf 918828892453707908) (lf 1026920777309929512) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098977826827436180) (lf 14228111444) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101304989) (lf 1130525564072607792) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 1071965570348154950) (lf 3244301) (lf 3244301))) (node (node (lf 10134659209) (lf 7527082324569524437036) (lf 10134659209) (lf 10134659209)) (node (lf 13624729795) (lf 8265105231896812109908) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 738667311682322444) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162439)) (node (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (node (lf 59928820162635) (lf 1080987064327864416) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291535) (lf 1071939182068891670) (lf 69826438291535) (lf 69826438291535)) (lf 3424627)) (node (node (lf 10994736881380117200906) (lf 8855401025763917086774) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 52232775721031) (lf 1130534358286712852) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 999890383721447462) (lf 16712130743) (lf 16712130743)) (lf 117658213859356))))) (node (node (node (node (node (lf 286725) (lf 131951865233436) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 1116992771199811638) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511405016791359471638) (lf 1130496975025029142) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147497) (lf 855777393057972266) (lf 8121147497) (lf 8121147497))) (node (node (lf 1140957193) (lf 475176) (lf 1140957193) (lf 1140957193)) (node (lf 4228309015) (lf 131955757547606) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034775) (lf 1130514569895690302) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 8781623067663315697738) (lf 3260687) (lf 3260687))) (node (node (lf 10805747849) (lf 100067101294636) (lf 10805747849) (lf 10805747849)) (node (lf 55531042086981) (lf 1035944469373599828) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 792710507210866700) (lf 61029808365607) (lf 61029808365607)) (lf 3342663)) (node (node (lf 11476967587) (lf 12080463924) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947084) (lf 1080989262411546724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16108085478) (lf 7969741122048971030554) (lf 16108085478) (lf 16108085478)) (lf 3408249))) (node (node (node (lf 1089541) (lf 954848890023739420) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 15301640250) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1549304248956297302) (lf 1130514567479771162) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 761917) (lf 8191210149419573297200) (lf 761917) (lf 761917))) (node (node (lf 10134659219) (lf 16643981352) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 126459138850916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 138002266128458) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 85232590957989897410068490) (lf 11543461932) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 1117009263874359380) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 792714905257377812) (lf 66528037642343) (lf 66528037642343)) (lf 3424599)) (node (node (lf 125906229436579) (lf 963869284760207412) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 138001997799494) (lf 5302214727) (lf 5302214727)) (node (lf 140753663541424) (lf 7010510433512864399392) (lf 140753663541424) (lf 140753663541424)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 85770363551772) (lf 13221666949) (lf 13221666949)) (node (lf 1369155862660481064) (lf 1117018059967332410) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 16711950553) (lf 1130512369127571492) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 8781623053369664536624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14295408787) (lf 1080981565829988392) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 8265096220299510841420) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 7969687068957837836296) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457325)) (node (node (lf 86322065875085) (lf 954857687458938924) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564253893) (lf 1080981565830152278) (lf 14564253893) (lf 14564253893)) (node (lf 109412288167125515646877738) (lf 6272631657866327261206) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3490145)) (node (node (lf 1324114369164140578) (lf 100061598400566) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5704933395) (lf 137997836746760) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 972865486348484640) (lf 2023603) (lf 2023603)) (lf 85769020833820))) (node (node (node (lf 80999653353768227677749252) (lf 1008905279020367912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187621) (lf 131955086458956) (lf 3557187621) (lf 3557187621)) (node (lf 6241869909) (lf 1130512369530224682) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 972881980096708670) (lf 3449251) (lf 3449251))) (node (node (lf 1252030385236402194) (lf 1117019159478976552) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 11732696719070832541726) (lf 9150593979034708475980) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 107598678076773038304280644) (lf 999873890375827464) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491)) (node (node (lf 6375858207) (lf 7896026217641687826484) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385855918090) (lf 136347495776346) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 8191210135125922136086) (lf 15906676909) (lf 15906676909)) (lf 3285391)) (node (node (lf 2751766537) (lf 12214845494) (lf 2751766537) (lf 2751766537)) (node (lf 102762974726248130400632852) (lf 1130525561656688652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7969759143044550311974) (lf 2023543) (lf 2023543)) (lf 100066027552796)))) (node (node (node (node (lf 548875) (lf 918820091930968092) (lf 548875) (lf 548875)) (node (lf 33538393350181) (lf 9150611981338590085174) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976533143) (lf 1130514567211335702) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153058410315284696) (lf 891806191687614506) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2214731785) (lf 131948912001064) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 15301640282) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1130534361105285182) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 122052770775120) (lf 3227925) (lf 3227925))) (node (node (lf 972865490509791368) (lf 819749697295401004) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 13758931139) (lf 8486511196778003169364) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 909804095912099852) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457357)) (node (node (lf 15235080355) (lf 7822338320538517733428) (lf 15235080355) (lf 15235080355)) (node (lf 112713566560397) (lf 1117019159479009382) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 792718202181648410) (lf 62129856913489) (lf 62129856913489)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 963856088204754972) (lf 4630585349) (lf 4630585349)) (node (lf 1450151) (lf 16643981370) (lf 1450151) (lf 1450151)) (node (lf 14564384981) (lf 1130534358689366042) (lf 14564384981) (lf 14564384981)) (node (lf 2056413) (lf 891809488611885104) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 112157300195368) (lf 10403111059) (lf 10403111059)) (node (lf 8120606761) (lf 15301853284) (lf 8120606761) (lf 8120606761)) (node (lf 53332689952801) (lf 16845176912) (lf 53332689952801) (lf 53332689952801)) (lf 3277089)) (node (node (lf 1269906) (lf 11543593004) (lf 1269906) (lf 1269906)) (node (lf 8412670172895966150788) (lf 1035945568885227606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227497) (lf 891794097059708948) (lf 62129454227497) (lf 62129454227497)) (lf 3391835)) (node (node (lf 125906229436549) (lf 1008905279691817012) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 1130480481410842632) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 7969786161343779700768) (lf 974931) (lf 974931)) (lf 327691))) (node (node (node (lf 1188972292932182020) (lf 819749693805658152) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 16174686381) (lf 126452293746746) (lf 16174686381) (lf 16174686381)) (node (lf 52233044189211) (lf 1130500274633703462) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018081) (lf 7969876249829001691198) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312389) (lf 7114276904) (lf 10537312389) (lf 10537312389)) (node (lf 4094074925) (lf 9150539935839179931724) (lf 4094074925) (lf 4094074925)) (node (lf 6913040483) (lf 8191093033839028895752) (lf 6913040483) (lf 6913040483)) (lf 3424565)) (node (node (lf 8117414157133615939724) (lf 1116987273641672748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14497136836) (lf 1117010363788755030) (lf 14497136836) (lf 14497136836)) (node (lf 7315742797) (lf 747680008495218710) (lf 7315742797) (lf 7315742797)) (lf 3424613)) (node (node (lf 126456052375714) (lf 1116992771199549494) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430150867) (lf 1130534357481406472) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8781623044573571514400) (lf 1859795) (lf 1859795)) (lf 94568469331996))) (node (node (node (lf 112710479093893) (lf 100059450884136) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 14227816532) (lf 3557072917) (lf 3557072917)) (node (lf 6510321741) (lf 1130525563669954602) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 7969903275824812474438) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965458) (lf 8456585256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 5570601027) (lf 1026932873683042380) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304034852) (lf 6493929530858903093260) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277119)) (node (node (lf 10625756950164884652048) (lf 9150404814656219037748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13691871426) (lf 8486529217773582450784) (lf 13691871426) (lf 13691871426)) (node (lf 69826572574827) (lf 891795196571336726) (lf 69826572574827) (lf 69826572574827)) (lf 3408241)) (node (node (lf 57727649128457) (lf 8412634131997808754742) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002018649834406084) (lf 1130494775867523092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 8191210143922015158310) (lf 8121147447) (lf 8121147447)) (lf 8264961085922410414108)))) (node (node (node (node (lf 9518817198302440800260) (lf 918820093004709916) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 97318390292645) (lf 1080963973644107830) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076770979996205891734) (lf 1130491477735243802) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754200461528) (lf 972870983906623530) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5436088337) (lf 14227767336) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 16643981402) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 1130534361507938372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 1071975465952804952) (lf 3277079) (lf 3277079))) (node (node (lf 118757994430600) (lf 918828887084318764) (lf 118757994430600) (lf 118757994430600)) (node (lf 125907840311491) (lf 1008922873220038740) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 972854492306014220) (lf 135805189808295) (lf 135805189808295)) (lf 3244369)) (node (node (lf 1351717) (lf 7896161325630509187124) (lf 1351717) (lf 1351717)) (node (lf 1062962225558880396) (lf 1117024657037197418) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454063665) (lf 891797395594592282) (lf 62129454063665) (lf 62129454063665)) (lf 3391869))) (node (node (node (lf 4630814725) (lf 8855446047466539712540) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 1117004865827602490) (lf 1564843) (lf 1564843)) (node (lf 16711885015) (lf 1130507970812559392) (lf 16711885015) (lf 16711885015)) (node (lf 2105533) (lf 7969903263730184568880) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 1008922871206674472) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399003) (lf 15436071014) (lf 34638710399003) (lf 34638710399003)) (node (lf 12986944728738600517664) (lf 1130534362850115672) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227943)) (node (node (lf 18143888187405) (lf 7822338316140471222316) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229558850871362) (lf 8486511197877514797142) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 61030211084363) (lf 972858890352525332) (lf 61030211084363) (lf 61030211084363)) (lf 3539291)) (node (node (lf 1026919682161262724) (lf 8855473082258443518004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396644407632502292496) (lf 1130491476527284232) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 7969849211738563002400) (lf 811059) (lf 811059)) (lf 774704900767809564))) (node (node (node (lf 1122437) (lf 94565113888808) (lf 1122437) (lf 1122437)) (node (lf 3959857203) (lf 131949851967546) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 909831583702794302) (lf 3187075) (lf 3187075))) (node (node (lf 14295408773) (lf 1035951066443415592) (lf 14295408773) (lf 14295408773)) (node (lf 12685058205) (lf 1026932871938129996) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 747672311913824264) (lf 15369789635) (lf 15369789635)) (lf 3178809)) (node (node (lf 2214846487) (lf 9150611975841031946284) (lf 2214846487) (lf 2214846487)) (node (lf 14497136776) (lf 1117015860944044122) (lf 14497136776) (lf 14497136776)) (node (lf 7584194605) (lf 7010555464011580047382) (lf 7584194605) (lf 7584194605)) (lf 3408231)) (node (node (lf 3288670247) (lf 117659958689846) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 1130496974353940492) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 747687705076613156) (lf 991349) (lf 991349)) (lf 98966515908636))) (node (node (node (lf 112160656171140) (lf 963870381587218472) (lf 112160656171140) (lf 112160656171140)) (node (lf 103915996881045) (lf 14227947604) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241755165) (lf 1130512369932877872) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 1071965570347958342) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 6715425585324827770924) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624713411) (lf 1117004865827848268) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 6125057699778824273932) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3178821)) (node (node (lf 15033704604) (lf 1116991671687921716) (lf 15033704604) (lf 15033704604)) (node (lf 1679437) (lf 1035951068054077536) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 972859988790345750) (lf 69826438324327) (lf 69826438324327)) (lf 3506545)) (node (node (lf 10994520700901422022666) (lf 8855392018564662329398) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 9003002018649834291348) (lf 1130514567077117972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 8781559997477323096102) (lf 7986798679) (lf 7986798679)) (lf 1035913683047759900)))) (node (node (node (node (lf 1335443) (lf 954848888949997596) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 14227767354) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348821) (lf 1130500273828397082) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 1071950177185366058) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 15301640232) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161190) (lf 15033253984) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15034212566) (lf 108859503738950) (lf 15034212566) (lf 15034212566)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 94565114003500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931077) (lf 1035944469642133588) (lf 13758931077) (lf 13758931077)) (node (lf 9076870067985174806694) (lf 747678908983590932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597)) (node (node (lf 55528894341157) (lf 954862085505450036) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 137999045009434) (lf 5436465227) (lf 5436465227)) (node (lf 140753663541484) (lf 84669375315994) (lf 140753663541484) (lf 140753663541484)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 1026906485403975708) (lf 10000375941) (lf 10000375941)) (node (lf 1958079) (lf 7114276922) (lf 1958079) (lf 1958079)) (node (lf 15101272277) (lf 1130534359092019232) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 999895880608383024) (lf 1810621) (lf 1810621))) (node (node (lf 10182836931262867980292) (lf 116556688949288) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 136355548954736) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490593) (lf 138004682096744) (lf 141302345490593) (lf 141302345490593)) (lf 3195179)) (node (node (lf 88521223397525) (lf 8855355984270085161004) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503777987) (lf 1026938371241181270) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 693636812966674454) (lf 61030076604459) (lf 61030076604459)) (lf 3293535)) (node (node (lf 56628540153895) (lf 98964503085108) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396716473473078755344) (lf 1130500272620437512) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007251) (lf 7969885240535582031904) (lf 2007251) (lf 2007251)) (lf 918820090991149084))) (node (node (node (lf 614411) (lf 98959939239976) (lf 614411) (lf 614411)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608357357895706) (lf 1130534359494672422) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 999903577189777470) (lf 3260675) (lf 3260675))) (node (node (lf 117110136348821) (lf 1080989262411497512) (lf 117110136348821) (lf 117110136348821)) (node (lf 69823216705591) (lf 8412724216084984234060) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 7969849198544423469064) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 4228112411) (lf 1116987273641803820) (lf 4228112411) (lf 4228112411)) (node (lf 58829979639883) (lf 126450951569498) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 792716004769005590) (lf 16175177957) (lf 16175177957)) (lf 3359083)) (node (node (lf 7046766631) (lf 126456051843126) (lf 7046766631) (lf 7046766631)) (node (lf 48933972369429) (lf 1130507969470382092) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 7969786163542802956324) (lf 2040053) (lf 2040053)) (lf 8264952078723155656732))) (node (node (node (lf 253969) (lf 1035927976698888232) (lf 253969) (lf 253969)) (node (lf 9002857884217955877012) (lf 14362034262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804045) (lf 138000521297968) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 972888576092667978) (lf 3293453) (lf 3293453))) (node (node (lf 14563860629) (lf 810742496966901804) (lf 14563860629) (lf 14563860629)) (node (lf 14161600707) (lf 8412679184486756958292) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7969741114352389636108) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 2886000675) (lf 12080332852) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 1117015861346893920) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143666995278) (lf 972859989864153110) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3473779)) (node (node (lf 11544125602) (lf 1008906378532306998) (lf 11544125602) (lf 11544125602)) (node (lf 48934106488855) (lf 1130488178931875862) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7010555475006696325162) (lf 16577781975) (lf 16577781975)) (lf 10469720092))))) (node (node (node (node (node (lf 548869) (lf 136349911810076) (lf 548869) (lf 548869)) (node (lf 59926672416811) (lf 100064014581814) (lf 59926672416811) (lf 59926672416811)) (node (lf 122610110881991) (lf 1130500273559961622) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147481) (lf 7969849217236121141290) (lf 8121147481) (lf 8121147481))) (node (node (lf 2214731789) (lf 6040272936) (lf 2214731789) (lf 2214731789)) (node (lf 3691307031) (lf 136353804124246) (lf 3691307031) (lf 3691307031)) (node (lf 53332690034767) (lf 138001460625470) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 1071967769371410506) (lf 3293455) (lf 3293455))) (node (node (lf 14563844233) (lf 7527091331768779194412) (lf 14563844233) (lf 14563844233)) (node (lf 11953868503918561476612) (lf 116555346821204) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 65428391780391) (lf 8781442889593360089100) (lf 65428391780391) (lf 65428391780391)) (lf 3195211)) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (node (lf 100344827939107644646129676) (lf 1117018059967381604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 747682207518474266) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 872488965) (lf 8855392004271011168284) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 15435874362) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709622509781) (lf 137999044706330) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020074998952721350716) (lf 855780693203468336) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10403094675) (lf 1032232) (lf 10403094675) (lf 10403094675)) (node (lf 3691421737) (lf 15301689444) (lf 3691421737) (lf 3691421737)) (node (lf 53332690051161) (lf 1130534361910591562) (lf 53332690051161) (lf 53332690051161)) (lf 3178785)) (node (node (lf 10470252690) (lf 123156845821996) (lf 10470252690) (lf 10470252690)) (node (lf 117111747289221) (lf 116556689129556) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243881) (lf 855765298430066708) (lf 62129454243881) (lf 62129454243881)) (lf 3490135)) (node (node (lf 99517413499013) (lf 1008905279020679220) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989323) (lf 138002266234954) (lf 6375989323) (lf 6375989323)) (node (lf 140753663525040) (lf 7969741125347505913888) (lf 140753663525040) (lf 140753663525040)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 9150666010240467468316) (lf 13221798021) (lf 13221798021)) (node (lf 11216124826914660876304) (lf 125352782102586) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1843417) (lf 1130514568150859812) (lf 1843417) (lf 1843417)) (node (lf 14093884496544902529086) (lf 999895881279586352) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99516339626131) (lf 1117010363385823272) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124085) (lf 8486457149184428113996) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564909216) (lf 7969714090555602108424) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522861)) (node (node (lf 88521223348365) (lf 963864885371519020) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277897) (lf 117656200757334) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 12282290339) (lf 1026920777309962294) (lf 12282290339) (lf 12282290339)) (node (lf 6107619411) (lf 1130522262853320712) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 87967910199328) (lf 2056419) (lf 2056419)) (lf 1116978477548240924))) (node (node (node (lf 81000833945388945089052676) (lf 1035926877187244072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187605) (lf 136353133035596) (lf 3557187605) (lf 3557187605)) (node (lf 6241869901) (lf 1130514568553513002) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8781623061066245931070) (lf 3482023) (lf 3482023))) (node (node (lf 1252047977422446610) (lf 126452293746728) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1564854) (lf 1008918475173527628) (lf 1564854) (lf 1564854)) (node (lf 107598678076773038304280612) (lf 972852293282758664) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)) (node (node (lf 1318945) (lf 8412535051706494795828) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 8456585306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 855766399552307222) (lf 15906480301) (lf 15906480301)) (lf 3309935)) (node (node (lf 7046766629) (lf 7822338321638029361206) (lf 7046766629) (lf 7046766629)) (node (lf 102762974726246480931749908) (lf 1130534357749841932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 7969786164642314584102) (lf 8523817079) (lf 8523817079)) (lf 7527091322972686172188)))) (node (node (node (node (lf 286739) (lf 8265060165114212745244) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1035927976967716918) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571270) (lf 137998776270870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477940) (lf 909820588586516522) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3288473609) (lf 136347495383080) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161703) (lf 15435874394) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701903) (lf 1130512371275055172) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162391) (lf 130849266532432) (lf 3162391) (lf 3162391))) (node (node (lf 118757994446996) (lf 8855256905078282829868) (lf 118757994446996) (lf 118757994446996)) (node (lf 14295802051) (lf 1008922871877861460) (lf 14295802051) (lf 14295802051)) (node (lf 108203214755541699262988326) (lf 999876089399083020) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490125)) (node (node (lf 12013887651) (lf 8265060178308352278580) (lf 12013887651) (lf 12013887651)) (node (lf 121509793800333) (lf 9150666050922397696102) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 792718203792261146) (lf 62129856913457) (lf 62129856913457)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 1116978477548650524) (lf 1409392645) (lf 1409392645)) (node (lf 1564849) (lf 1032250) (lf 1564849) (lf 1564849)) (node (lf 15101272279) (lf 1130494776672829472) (lf 15101272279) (lf 15101272279)) (node (lf 2056381) (lf 891809490222497840) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 1080976068271767592) (lf 12013723795) (lf 12013723795)) (node (lf 171531867439156) (lf 15435907174) (lf 171531867439156) (lf 171531867439156)) (node (lf 53332555800657) (lf 138004682096720) (lf 53332555800657) (lf 53332555800657)) (lf 3309861)) (node (node (lf 1286173) (lf 131952938975276) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1080981565830021206) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 972858889278717972) (lf 66527500738601) (lf 66527500738601)) (lf 3440987)) (node (node (lf 810742502000967812) (lf 1008905281033994292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 792721502327144480) (lf 1007715) (lf 1007715)) (lf 12214255627))) (node (node (node (lf 145136608681988) (lf 94561892663336) (lf 145136608681988) (lf 145136608681988)) (node (lf 16107577516) (lf 131948912394298) (lf 16107577516) (lf 16107577516)) (node (lf 51133398212635) (lf 1130507971215212582) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248952545) (lf 891817185193279550) (lf 17248952545) (lf 17248952545))) (node (node (lf 12147990677) (lf 131948912263208) (lf 12147990677) (lf 12147990677)) (node (lf 4094074909) (lf 954875279644983372) (lf 4094074909) (lf 4094074909)) (node (lf 7181475939) (lf 6494001586253917896712) (lf 7181475939) (lf 7181475939)) (lf 3473717)) (node (node (lf 8117414155484147122316) (lf 1008900882987483180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 118760544960648) (lf 1035951066443415642) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315742765) (lf 6494019608349008805910) (lf 7315742765) (lf 7315742765)) (lf 3457381)) (node (node (lf 2751782949) (lf 100064014319670) (lf 2751782949) (lf 2751782949)) (node (lf 14295916739) (lf 1130485979237498892) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 1071944679627227168) (lf 1859763) (lf 1859763)) (lf 8412490002516081475612))) (node (node (node (lf 112711552835717) (lf 12214255656) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025196665124454420) (lf 123159530176596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321693) (lf 138000118644778) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 909835983359918150) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 1117024657037197352) (lf 12282159251) (lf 12282159251)) (node (lf 5033746499) (lf 1035940071595622476) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 675616916899020812) (lf 125909316706469) (lf 125909316706469)) (lf 3309887)) (node (node (lf 10625756950164884652048) (lf 819754096684089396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1671371) (lf 8855464099248444571744) (lf 1671371) (lf 1671371)) (node (lf 62129856929871) (lf 909809593470238742) (lf 62129856929871) (lf 62129856929871)) (lf 3441009)) (node (node (lf 7046766601) (lf 8855355989767643299894) (lf 7046766601) (lf 7046766601)) (node (lf 9003002018649834406036) (lf 1130496974890811412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 855775195645329446) (lf 8523800679) (lf 8523800679)) (lf 8412535038512355262492)))) (node (node (node (node (lf 1204357) (lf 8855355975473992138780) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 100064014712886) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061472918) (lf 1130493676758532122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 93465468338218) (lf 2056315) (lf 2056315))) (node (node (lf 5436219409) (lf 14362001448) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 1032282) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664121374) (lf 1130514570432561222) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 1071978764487688286) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 963864884029112364) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1026937270387376212) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1071933684510949388) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3342673)) (node (node (lf 29140078370853) (lf 8265096207105371308084) (lf 29140078370853) (lf 29140078370853)) (node (lf 1062970472097464460) (lf 136347898544234) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13577312605488510992464) (lf 909811792493494298) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3416479))) (node (node (node (lf 9463472261) (lf 9150593952646429409308) (lf 9463472261) (lf 9463472261)) (node (lf 1958059) (lf 1117009263874179130) (lf 1958059) (lf 1958059)) (node (lf 1777879) (lf 1130514567882424352) (lf 1777879) (lf 1777879)) (node (lf 2007229) (lf 909823888732012592) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 1026937269984591912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 16107044970) (lf 33539064422427) (lf 33539064422427)) (node (lf 12986944728738600452128) (lf 138003608305758) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3260711)) (node (node (lf 51129505521677) (lf 8412634126500250615852) (lf 51129505521677) (lf 51129505521677)) (node (lf 1468229559387799623) (lf 8855446079352376918102) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 59930565173323) (lf 1071938082557460500) (lf 59930565173323) (lf 59930565173323)) (lf 3211615)) (node (node (lf 1026919682631049348) (lf 1035926878798266420) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12396716465226540220432) (lf 1130493675550572552) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 679987) (lf 8191210140623480274976) (lf 679987) (lf 679987)) (lf 810733698323644444))) (node (node (node (lf 106507) (lf 1080958476085461032) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 116561923440716) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 137999850012710) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 7969903271426765963326) (lf 3195139) (lf 3195139))) (node (node (lf 14295670933) (lf 123153758814248) (lf 14295670933) (lf 14295670933)) (node (lf 12684992669) (lf 1035940071327088716) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 7969759126551875895304) (lf 15369789603) (lf 15369789603)) (lf 3227961)) (node (node (lf 4228128799) (lf 1035922479409578028) (lf 4228128799) (lf 4228128799)) (node (lf 14497120392) (lf 125351439925338) (lf 14497120392) (lf 14497120392)) (node (lf 7315693645) (lf 792716003158392854) (lf 7315693645) (lf 7315693645)) (lf 3424615)) (node (node (lf 26940786663433) (lf 12214550582) (lf 26940786663433) (lf 26940786663433)) (node (lf 963886882651390098) (lf 792710508083281932) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 958565) (lf 7010528450110397169700) (lf 958565) (lf 958565)) (lf 7527082315773431414812))) (node (node (node (lf 112161729912964) (lf 100061598367784) (lf 112161729912964) (lf 112161729912964)) (node (lf 1098981675319574692) (lf 131955623329876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101305045) (lf 1130514568956166192) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 972886378143219782) (lf 3178765) (lf 3178765))) (node (node (lf 117659959222418) (lf 810742494819418156) (lf 117659959222418) (lf 117659959222418)) (node (lf 14161584323) (lf 9150666036628746534988) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 6493992581253686394892) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3195205)) (node (node (lf 1335331) (lf 112162266251316) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 123153758896224) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833871) (lf 999881586957221910) (lf 61030076833871) (lf 61030076833871)) (lf 3359091)) (node (node (lf 10994736873683535806474) (lf 954863185017077814) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1761367) (lf 137998642053140) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 972868784883367974) (lf 16712130791) (lf 16712130791)) (lf 112160655638556)))) (node (node (node (node (lf 1597587) (lf 8265096193911231774748) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 14362001466) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882133) (lf 1130507970409906202) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 7231979457584931782704) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 15435874344) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161174) (lf 131956428636256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1835231) (lf 1130534361642156102) (lf 1835231) (lf 1835231)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 112161729380396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369674949) (lf 9150621005030519259220) (lf 15369674949) (lf 15369674949)) (node (lf 62129454243941) (lf 765693307493105684) (lf 62129454243941) (lf 62129454243941)) (lf 3490133)) (node (node (lf 88253503491431971867082756) (lf 963869282344288308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465223) (lf 137999716098084) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837104) (lf 972862188887408666) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 1035913683316555804) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 131948912263226) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 1130494776941264932) (lf 16711885013) (lf 16711885013)) (node (lf 9445858999802391134396) (lf 96764003221552) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10182981059645083369476) (lf 1008923970718318632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550665770) (lf 16107159664) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564942040) (lf 7453115184498247565320) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260715)) (node (node (lf 88521223397517) (lf 9150503889449974857772) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503909063) (lf 1035945569153761366) (lf 15503909063) (lf 15503909063)) (node (lf 58830516477995) (lf 7010483406417541988374) (lf 58830516477995) (lf 58830516477995)) (lf 3318163)) (node (node (lf 1324087979945549858) (lf 1116991672091082804) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1728595) (lf 1130507969201946632) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 891800694129475616) (lf 2056439) (lf 2056439)) (lf 954848888546983964))) (node (node (node (lf 1155085) (lf 12080021544) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 125358016593996) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 1130500274902138922) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3285391) (lf 104460584615998) (lf 3285391) (lf 3285391))) (node (node (lf 117110136283269) (lf 1117018059967332392) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705567) (lf 8486511192379956658252) (lf 69823216705567) (lf 69823216705567)) (node (lf 59930430972003) (lf 855758702970912776) (lf 59930430972003) (lf 59930430972003)) (lf 3391803)) (node (node (lf 6375596059) (lf 9150666019036560490540) (lf 6375596059) (lf 6375596059)) (node (lf 58829979607107) (lf 1080990361923141722) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177933) (lf 8781442895090918227990) (lf 16175177933) (lf 16175177933)) (lf 3391851)) (node (node (lf 57727112241161) (lf 12214681654) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 1130512367516958732) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 792723701350400036) (lf 2007269) (lf 2007269)) (lf 8412526031313100505116))) (node (node (node (lf 253963) (lf 100062672109608) (lf 253963) (lf 253963)) (node (lf 1098981675319459988) (lf 123159664394326) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832803997) (lf 1071953476190060592) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 111057654382666) (lf 3162383) (lf 3162383))) (node (node (lf 10805764233) (lf 810742498040643628) (lf 10805764233) (lf 10805764233)) (node (lf 15235342531) (lf 8486466160781729382484) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 765688909446594572) (lf 61029942616135) (lf 61029942616135)) (lf 3227975)) (node (node (lf 3422904355) (lf 123157382692916) (lf 3422904355) (lf 3422904355)) (node (lf 42336231399437) (lf 8855473108646722584676) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541573198) (lf 8781623039076013375510) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3506547)) (node (node (lf 1417261) (lf 1026920777310224438) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1130491477466808342) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 7969786166841337839658) (lf 16577781943) (lf 16577781943)) (lf 123155772080156))))) (node (node (node (node (node (lf 155659) (lf 10470015004) (lf 155659) (lf 155659)) (node (lf 33538124898341) (lf 8412724203990356328502) (lf 33538124898341) (lf 33538124898341)) (node (lf 122610110881943) (lf 1130507970141470742) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121032793) (lf 8781505956480817807402) (lf 8121032793) (lf 8121032793))) (node (node (lf 3288473613) (lf 126450682773544) (lf 3288473613) (lf 3288473613)) (node (lf 7986405415) (lf 14362329174) (lf 7986405415) (lf 7986405415)) (node (lf 69825498701915) (lf 1130525565012131902) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 118754235842640) (lf 3326223) (lf 3326223))) (node (node (lf 14563942537) (lf 7822239236948668891180) (lf 14563942537) (lf 14563942537)) (node (lf 11953940561512599404548) (lf 1117009263874228308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 7969849200743446724620) (lf 61029808136231) (lf 61029808136231)) (lf 3260747)) (node (node (lf 15235063971) (lf 136351522422836) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114897932) (lf 9150666049822886068324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946281) (lf 7453250302382673575962) (lf 62129856946281) (lf 62129856946281)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 9150539909450900865052) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 868410) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564384981) (lf 1130525562596212762) (lf 14564384981) (lf 14564384981)) (node (lf 2105595) (lf 8781505959779352690736) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 954875276826345512) (lf 12013707411) (lf 12013707411)) (node (lf 8120623157) (lf 131956697071716) (lf 8120623157) (lf 8120623157)) (node (lf 53332690018385) (lf 122053643190352) (lf 53332690018385) (lf 53332690018385)) (lf 3211553)) (node (node (lf 1278107) (lf 125355869110316) (lf 1278107) (lf 1278107)) (node (lf 125907840311429) (lf 9150666041026793046100) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500754985) (lf 855765300040679444) (lf 66527500754985) (lf 66527500754985)) (lf 3342681)) (node (node (lf 125906229502117) (lf 98963160776756) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731147) (lf 138003608412254) (lf 7449731147) (lf 7449731147)) (node (lf 1007735) (lf 747685506053357600) (lf 1007735) (lf 1007735)) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 1080949680932519964) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369155862660481040) (lf 126450951569466) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 16711950553) (lf 1130534359360454692) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902398014) (lf 8781650074967428808752) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525670547) (lf 117656200593448) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124077) (lf 954875278302806092) (lf 4094124077) (lf 4094124077)) (node (lf 1153045214430691488) (lf 6125057697579801018376) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3178801)) (node (node (lf 103914654638221) (lf 1035922479141044268) (lf 103914654638221) (lf 103914654638221)) (node (lf 14564253833) (lf 9150666042126304673878) (lf 14564253833) (lf 14564253833)) (node (lf 7584194667) (lf 7969741119849947774998) (lf 7584194667) (lf 7584194667)) (lf 3375461)) (node (node (lf 127005875298467) (lf 1035927976698921014) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839151123) (lf 1130525561388253192) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 1071944679627030560) (lf 2056403) (lf 2056403)) (lf 85770363011100))) (node (node (node (lf 81000834017446539126980612) (lf 1080962874132037672) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094074917) (lf 13691240524) (lf 4094074917) (lf 4094074917)) (node (lf 6241869853) (lf 138000118448170) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 1071961172301643838) (lf 3514795) (lf 3514795))) (node (node (lf 1252047979033059346) (lf 131948912394280) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1597507) (lf 8855464088253328293964) (lf 1597507) (lf 1597507)) (node (lf 107598678058756990325784612) (lf 6051207673089068548108) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211583)) (node (node (lf 53328528777233) (lf 8486322028001467220020) (lf 53328528777233) (lf 53328528777233)) (node (lf 13691871426) (lf 131949851967578) (lf 13691871426) (lf 13691871426)) (node (lf 1957999) (lf 891795194960723990) (lf 1957999) (lf 1957999)) (lf 3342703)) (node (node (lf 3288670217) (lf 918834385582129206) (lf 3288670217) (lf 3288670217)) (node (lf 102762974726248130400518164) (lf 1130485979774369812) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 792724800862027814) (lf 8121147495) (lf 8121147495)) (lf 7822239228152575868956)))) (node (node (node (node (lf 548883) (lf 8412634117704157593628) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651620) (lf 8855473083357955145782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8191327264458147414166) (lf 1130525562327777302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 7969903260431649685546) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5435957257) (lf 8456192040) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730988573316399126) (lf 868442) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451415) (lf 138001863278660) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 999917871512141912) (lf 3211543) (lf 3211543))) (node (node (lf 118757323341960) (lf 819749698637578284) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369543875) (lf 8855446078252865290324) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 76972793921548) (lf 127008828350631) (lf 127008828350631)) (lf 3178833)) (node (node (lf 15235113123) (lf 918833287144243252) (lf 15235113123) (lf 15235113123)) (node (lf 1062970472097464516) (lf 1080990362862747750) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856716849) (lf 8781442897289941483546) (lf 62129856716849) (lf 62129856716849)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 8412724189696705167388) (lf 4630618117) (lf 4630618117)) (node (lf 1958065) (lf 112156226453562) (lf 1958065) (lf 1958065)) (node (lf 136904298930391) (lf 1130496975696117792) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 8781541988576371720240) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 1117004865827602472) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058061565992) (lf 131956831289446) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332287299617) (lf 118755511042136) (lf 53332287299617) (lf 53332287299617)) (lf 3162407)) (node (node (lf 18143888236565) (lf 136350985551916) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687883331) (lf 1117010363385856086) (lf 56630687883331) (lf 56630687883331)) (node (lf 66528037642281) (lf 81370840432660) (lf 66528037642281) (lf 66528037642281)) (lf 3473755)) (node (node (lf 1026919682631049378) (lf 1026919678201331764) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62128917192783) (lf 1130485978969063432) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007699) (lf 8781442900588476366880) (lf 1007699) (lf 1007699)) (lf 1035945568885194763))) (node (node (node (lf 1188972292932182020) (lf 11543085096) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1466419) (lf 8456585274) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 1130511269750145062) (lf 52232909905995) (lf 52232909905995)) (node (lf 141303889133792) (lf 7969885257028256448574) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 14295474325) (lf 136347495645224) (lf 14295474325) (lf 14295474325)) (node (lf 4094009373) (lf 9150548943038434689100) (lf 4094009373) (lf 4094009373)) (node (lf 7181492323) (lf 7010510420318724866056) (lf 7181492323) (lf 7181492323)) (lf 3522869)) (node (node (lf 8117414157133615890572) (lf 1026915280154820652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13289160840) (lf 123152416637018) (lf 13289160840) (lf 13289160840)) (node (lf 7584194661) (lf 765694405394120726) (lf 7584194661) (lf 7584194661)) (lf 3506533)) (node (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 1130493675819008012) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 6494001601647080685604) (lf 1728691) (lf 1728691)) (lf 8486276978811053899804))) (node (node (node (lf 112711552966797) (lf 918834384642424872) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996995749) (lf 125358553464916) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241820749) (lf 1130534359763107882) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 8781560015069509140550) (lf 3227913) (lf 3227913))) (node (node (lf 14429642899) (lf 131949851967528) (lf 14429642899) (lf 14429642899)) (node (lf 5570650179) (lf 9150621000632472748108) (lf 5570650179) (lf 5570650179)) (node (lf 130307497435301) (lf 6272586616372495335436) (lf 130307497435301) (lf 130307497435301)) (lf 3350935)) (node (node (lf 1297089471455674384) (lf 12080070708) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13691871426) (lf 9150612004428334268512) (lf 13691871426) (lf 13691871426)) (node (lf 69826572574823) (lf 7969903249436533407766) (lf 69826572574823) (lf 69826572574823)) (lf 3457393)) (node (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 1130500273425743892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 7453376409769309945894) (lf 8523800663) (lf 8523800663)) (lf 10469457948)))) (node (node (node (node (lf 1335429) (lf 9150503880653881835548) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1080963974583681078) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798001593970114710) (lf 1130494776270176282) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 972870984980430890) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 737320) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 125359358771296) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658223678075989245982) (lf 138001997496390) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326231)) (node (node (lf 50031738724379) (lf 94564040261676) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295867589) (lf 9150611997831264501844) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846502) (lf 675621313334919188) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375445)) (node (node (lf 55528357437477) (lf 8855392017465150701620) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 1117024657439916144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 972862187813601306) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3441021))) (node (node (node (lf 10000343173) (lf 1008892086894460956) (lf 10000343173) (lf 10000343173)) (node (lf 1564839) (lf 123151745499194) (lf 1564839) (lf 1564839)) (node (lf 16711885015) (lf 137999447359520) (lf 16711885015) (lf 16711885015)) (node (lf 1941725) (lf 8781560002974881234992) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 116555346772008) (lf 1220629) (lf 1220629)) (node (lf 34638576115755) (lf 16643981418) (lf 34638576115755) (lf 34638576115755)) (node (lf 12986944727638820388896) (lf 1071978764957499486) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309863)) (node (node (lf 85837127663781805736280084) (lf 8486421102795223040044) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504854511682) (lf 9150593984532266614870) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 59930564976683) (lf 5903651740395191353366) (lf 59930564976683) (lf 59930564976683)) (lf 3244383)) (node (node (lf 1368103) (lf 1080962874132480052) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298487312) (lf 1130494775062216712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 111830139851395718072385586) (lf 855771897110446112) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 819740897712603164))) (node (node (node (lf 221195) (lf 1116987273641295912) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357961290) (lf 1130525563401519142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3219847) (lf 909831585313407038) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 1035953265466703912) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915929829532) (lf 1117004865827717196) (lf 103915929829532) (lf 103915929829532)) (node (lf 15504007363) (lf 7969786148149640167432) (lf 15504007363) (lf 15504007363)) (lf 3277113)) (node (node (lf 6375612447) (lf 9150620983040286703660) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 1117018059967332442) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 7969786155846221561878) (lf 7315693613) (lf 7315693613)) (lf 3457383)) (node (node (lf 57727649128487) (lf 123157516910646) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 792710508485935116) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 765702103586127908) (lf 958549) (lf 958549)) (lf 7822230220953321111580))) (node (node (node (lf 112161730035853) (lf 1008906378532012072) (lf 112161730035853) (lf 112161730035853)) (node (lf 1098981675319574676) (lf 136353669906516) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101305037) (lf 138000521101360) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 8781623065464292442182) (lf 3195149) (lf 3195149))) (node (node (lf 10805764245) (lf 98967589650476) (lf 10805764245) (lf 10805764245)) (node (lf 15235326147) (lf 963886874530332756) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 7010501415318493364236) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227973)) (node (node (lf 2617548835) (lf 116560312827956) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140427) (lf 9150666047623862812768) (lf 51132727140427) (lf 51132727140427)) (node (lf 69826438324303) (lf 82470352060438) (lf 69826438324303) (lf 69826438324303)) (lf 3391859)) (node (node (lf 10994736881380184383498) (lf 8486466144289054965814) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 52232775721043) (lf 1130525562193559572) (lf 52232775721043) (lf 52232775721043)) (node (lf 16712130775) (lf 972868785957175334) (lf 16712130775) (lf 16712130775)) (lf 116558702215196)))) (node (node (node (node (lf 1597603) (lf 8412670146501176623132) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 737338) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769431) (lf 1130511268944838682) (lf 66526963769431) (lf 66526963769431)) (node (lf 893021) (lf 855780691592855600) (lf 893021) (lf 893021))) (node (node (lf 3422740499) (lf 868392) (lf 3422740499) (lf 3422740499)) (node (lf 1107986125593821334) (lf 136354475212896) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15034212566) (lf 138002265931850) (lf 15034212566) (lf 15034212566)) (lf 3277083)) (node (node (lf 85232590957989897477251082) (lf 116559775957036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14295801989) (lf 1035944470984310868) (lf 14295801989) (lf 14295801989)) (node (lf 66527500755045) (lf 7010555462912068419604) (lf 66527500755045) (lf 66527500755045)) (lf 3539285)) (node (node (lf 99517413499043) (lf 8265105214304626065460) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 138000118751274) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990128) (lf 8781623041275036631066) (lf 132507124990128) (lf 132507124990128)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 9150620974244193681436) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 8456454202) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777877) (lf 1130496975964553252) (lf 1777877) (lf 1777877)) (node (lf 69826975227967) (lf 1071953475720052784) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10537312403) (lf 1026938369496236072) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 16644030584) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714764448) (lf 630578719991365640) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309867)) (node (node (lf 103914654638235) (lf 954857686116761644) (lf 103914654638235) (lf 103914654638235)) (node (lf 127008023044291) (lf 9150621006130030886998) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133265261609034) (lf 7969714098252183502870) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408225)) (node (node (lf 1324114368224616482) (lf 12214288438) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5839167571) (lf 1130512367248523272) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 909815091028377632) (lf 2023651) (lf 2023651)) (lf 1008892084880736284))) (node (node (node (lf 24740152582149) (lf 918833285130780712) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282388627) (lf 126457528238156) (lf 12282388627) (lf 12282388627)) (node (lf 1810525) (lf 1130507971483648042) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1071961172301447230) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 125352782102568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1432179320012849182) (lf 1008918473831350348) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 59930430971973) (lf 8191237149027105013768) (lf 59930430971973) (lf 59930430971973)) (lf 3440955)) (node (node (lf 4228112407) (lf 100067638165556) (lf 4228112407) (lf 4228112407)) (node (lf 99739700883462732043010058) (lf 126452293746778) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 855766397941694486) (lf 16175177901) (lf 16175177901)) (lf 3441003)) (node (node (lf 3288670245) (lf 131953610063926) (lf 3288670245) (lf 3288670245)) (node (lf 51132995510293) (lf 1130514566540247052) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007253) (lf 7969849213937586257956) (lf 2007253) (lf 2007253)) (lf 8855247889082935050268))) (node (node (node (lf 647199) (lf 1116992771199516712) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 1130534360165761072) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 1071967769371213898) (lf 3211535) (lf 3211535))) (node (node (lf 14563942551) (lf 8855247897879028072492) (lf 14563942551) (lf 14563942551)) (node (lf 14161633475) (lf 8855401042256591503444) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 7010555458514021908492) (lf 61029942616103) (lf 61029942616103)) (lf 3260743)) (node (node (lf 6644129827) (lf 125356405981236) (lf 6644129827) (lf 6644129827)) (node (lf 59928820162629) (lf 9150621013826612281444) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584177088541540430) (lf 1071939182069088278) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3252619)) (node (node (lf 26941055131685) (lf 1035927976699183158) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151174) (lf 1130493676490096662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 792726999885283370) (lf 16577650871) (lf 16577650871)) (lf 125354795368476))))))
set_option maxRecDepth 524288 in
private def p27778 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x255475d8c3b1e2630ac172827f024208546378f1b0ca61a343578f1718b60a4c608891502b2038a78dc2e512aa048410c8c7f1e1e2f2c0468ebb187617242de866b1e2223d2789c13d024d3c4607b804b004e2fe2787c2e51d7630ec11b85c90b7a03f414f4ebb92aa048410c8c7f042a31bc7878091046e316c0bd82e504fe3c6a5d4c2e512aa048410c8c7f03aa0854637817b012207f47894955824223ee11681ae8caf1e3c34d41af8c5a18a41198222824308cc6378955045a31fc0d7820317ca07fc623803d00e204f4615812d035e08cc6378955045a31fc1018be503fe311c01e8071028a2fe403a8059013623ec0908c1102b22ea4071868f0d22195c32c869b0d0204740408ebb194a3b6e1cd8cac824323ec0d7823318de25541168c7f04062f940ff8c47007a01c403a837300b2048475d8ca508a632e465684a107ea3b6c2058c9c9db70e6c17683310df2194c38783b50b2632ea75dc3731dbe0e2c64e8c93195a0e74174865d1972127425084a307ea3aea383c78d0df119761ce815d010219f434086530cb21c3c37e83b309060cc2090cc7f04062f940a28bf9013601640908ca51dbe0e2c64e8cad073a197465c815d1e411a7e3c7867e8cbb3b7c24e84b90695048663f820317ca05145fc809b06e60164656839b1e423c4465c8edb0e0e197434f812103e22a3a76dc05906be0bb464e81711db53c8608e869b0cae3c7e33f808091f708b447d8c7e97530a1411b8c5a92ab30ec5d4812d024e25546154ba9846631bc1728ba90526316c0bd827f18763c3c6598f1b1e3b08b463f4f1b83a606f40b486af0f1a1a9278cc16901023c0e78086a4996732cc61d4ba985ca17242de88f4928b194c335804a9253038c0de86930ec61ad23b4c0e300961a34358c78d0cd519a63c78688835f06bc11b822d18b6074c63f41af924606bc49842438f421dd20d7c669035e1da449382e504fe0a4c116823318b631fc637817b037a016435786b10d66194c32b86590d8e1aec34081f50a92090c65c8949010223ee04a8cac8487316c2e285bd090212842058c9d0a3624a475182430bda14047724669835e30443348cb90466128463783f511f6245604b809d1e0519a660881af091e19a42298c2b025608cc04b8c6f11f70b9413f823701d6316c34a817b037a197c35b4669891e12043b48927175218542e385bd194a3b7c119841718de24544a284cd0a9214fc3ad86690f2223ec6158f15825600741b848fb8a92112c15a862491eb08dc14f475d8f2a1d720dac6b70102197c34241af9e2a3c3c61d8f19185605646088769124e03dc31685c90b7223d413b8017835e005c0da48f58c5a17242dc8c4704f6066447d811911e93c667878c3b00fa01ec3b48927024e04ac09d812d027a005400d809717f22f9401680630cf219643458f150362311c0cc80ba9e1f05440a98f0e9e2f05ec0de4f1580f608dc116823318b631fc637817b05ca3c4e13f81bd0d5e194c36382409e2305840ae8f0f982230ac786c0ab02553c2e1208f0981023c1e3638f018f1a19f2751c09504821b1c329867d01020e6c1ce876e9967024c6564955825a04bc0988bf917ca252e01d807092930ea41d2876f993a3b7c65247698ed2189c2de85b90c191996332876e926f3a8c3044769996618a431385c50b7213c44a589370b361da249bccbb0b7218a42e284f10b7a148c49b83430a291da64ac894906320c3c3b4893a926f25544a38319061e1da449b494b8b8a16e4314894b09e132ce6598f009e0b006400f81ac9e0704ac6154f018c52189c2e285bd0b7213c4305894b86320c3c4ad894b127a1da61b783591949198e3cf87a50cd2198c3b487550b2e074c2854cb39966181c65d4eff8bbe0c5c23d83ea8853177c214860e831306240c585d09dfb176c21e860a8ccf199c3c54efb81e20a7a77cc117026d3bde2f28ece9deb0b4c0668eeb8bc2095c13b44b58c4a12d477587929ddb3bb42594ef38bb619243054ef1830a0082777c5f10c8d3bb638c8eeb8f2a1cfa774c5df079610ac23e80cf07d93b3e30b86468d97189476786ca8ef31de42db471b8f0e1c6a773c5db0bea1832394c7310e8a1b8a390c7a10e5119462ed860a87931e8439042eb8f0e1b2a019c6250f221e5c33486630e521d443a5845709c613942d582eb0066142c0bb83c107920c1400986f30f1a1942772c6170c8616543cf87a10ed11d0625887850f0e1d02771c5dd09e218dc1f54ee185f20da276fc2f906e1184e32586129dbb0914357878d0d8d3b3676686109db7102c24c4ed98dfe3b5e3b186929dab153c769c5d509d63b46312874b1d9f1e1c3cb4185830a061c2e84ecd8bee126a765c59b045e1692764c0a907a93b1e23b83949d8b16fc2e584109d8717d43084ec187360eda75fc47707313af62ed86129d770cc41d98eb98df23ade3c6870e882b03040cf8020881f10542e0840e9d6b2f042298bc69d6706ac0d180209d63115c31287291d5f1e843c84ead8f061d263ca87489d57083c754c6250d861dc43cc45bb8b8e16ec2b28ea788ee18f2752c46108b13a8e3c08ea18f421e7a74fc5cb0b82146474ec2390a292bfe57f8b0f083a2cd257fc41f08422bfa74dc3cd079e008274cc4610c36120c1e284569d2f3a5c15489d3083e275a74bc895083e2262304c5d30c11) (q (ReplayFast.packedGroup 6 0xe9c637500f9902321c76f8453190540367c2845318d5402e000804ca0130ff407249bb9e22402451f8123013a26ea804cfc70576300c635864107fa125a803c37306d9401601f8070a0070dcc1d9500182fe05f42ac8eae9f233ecc7c88c2a86cb14ec1b24fd59faa307a7ffc3ab073a32b27fec3f51ff702740724ff989563f127fbc2e705da3e7a7fac2bb001e0044091835d03f13fce14180e29fe319041704fef9dbe3282330c661193a0e8c6524fed8cfa02027f5cf11183205ec0da4f0781023c1c1244f359e6a32827f4c28d05123aba7f3c53b147506d60da81be9fcb114c44b47778f2a1ddc2db467b80c619ec35b4fe393aa2a5416d8a1e9fc3073c7efc02900953f7615d82de9fb72ea40284fd98946126a623cc6f0426311a7ebc53b19412fae012802717a2050c5f54fd5805601327e9c28319053f4631386290b493cce1418c5e8ed3252439e86b7037a00340018768929319cc34a8f32875b0eb44a44f279e4e07027e7c7630dd53f360ee8c889e070204781816e9f970e940404fc998e20a2c60246bf8e7a1afa7e3cfc71855084e0c182129f8f0aec63746f78efe1bda381c6ef0e053d467a880808d13020434483b29f8b02041dc86899d6e19f205dc68901753f0e62e82bb18e1084e10981fa9f8301047dfc18103593dfe0418063009a19e67bf86789f7b02740714fbb88c20f1424184589f7301640f94fb7844e08a411246dd8f2a1b727dacf2f0d513ece07f8f0d025217242de8fb191ea0a727d2c58f156903fe07f8c1b113e07a461440ff81fe2fa409485c90b7a3e9407c822d05393e967d28bb09f5f1a4c3b186ff06693eb63bf86fd06653e9e2e485bd05353e967d28c288cf71cf433d4fa583da227a07fc0b70252227c316862b1f4a0aac7d380ff02922adc4008441017229ca7d5c2191ead03fe2e485bd020e03fc5d8829d03ce3ea61168c1a9f4f16e42de86270c1e2ada7d2c0b70b9218b42dc8277130526ee6078641182126e631287830f2a1e4a4d5c08112ab255402649a78dfa2686176833082532ae409446678cce1c72094c9dd13760b9460e862d0b7217244d082770182033409449a1913e16e42de86150c4e0aa415289a71372183c21b8447134226ac1e2848f0c8e3a945a2c7a30e571e5439549bb913e26ec1548b9493772d9444f862d0b7217242de8627054a183c4dd8437088e09dc5a2849b16ea030406684830252309a3c2c7870f093e8e34280809f4330747868c068e4b1c943a287a88e331e5438c4f9f86e2320a7cec58f14992ae65138ab913b93e6e27d8f99849216142c146478bde122c3234f9799060e9c6454f9583f6006c0954f9382ea07ea7c7c02b009d2ae616d8ab89e5700940138bdb17e2050e052814302513bde1d483a5073e3dbc611485984aa0b6c15f479f8f421e7c77b46898d121e3c3364853847a08ec0908f8f10b2214c2b58f2b10a93e4660c853b18453e3e11b81d303d231627c6c1d3182d3ad675a8bb09ef3074c62b4491823212446134c3d87520e947bc41e183c230f27c5c0a502553e0661a815318153c86617815102a630647868c028af33c8434186b5010215e40e1469f83ea020434f86ba942b3e0450a8bd29f130eac1d383a11f0f3dbc64f4f8598ca3b7c631491582f624527c1c17b0a0e070a7c0c20d040630fa7bfc77f0cdd3db60ea8f6c9efb14ec6294f7b874e0eac7bccc531dbe31427bbc0811e5203aa7bac3f507fa128462b4f73812a020236dc7a10db53dc61428a0c9edf3b7c64b4bcf812202345d94a1583fe2f3a509ca15142615bc5064f6d804e012a7b5cc530a0e3252784cf0904893da660b8c230a0e3b7c6104f6798a213f462c4eaf8b6e189475787749ecb3d843234f638ba63bdc7b0c6251d5e1e7a7afcea10e8d3d7664b8f3919512f765ee8f3917c53d6e27282438b6e090c3a34f598b422d9a7abc03d00e13d563c786ba9e4f3c9c3594f538ad62d7a76ecc5317823d0c0468edc9ea319f43c686749e9f00fc03a4f4d806a01c278eca4b0ad6291a330c3a70756325232fc7030102198434346538d5e1adc329865f0cd61c0478e4f4b809e000c0df4f498d02020232cc0810cfa1a0432986590cd61bf478ecf1d009d3d1e04083330d023d163bf86fc9e8705ec0df4f4185da0cca79fc2ed07fa0cda79ec50706653cee7898c309e73102c2504f3798ea3b7c6394f359dbe3262799c04b0002038a123c0950742091a798cf2901013c8e79180809e5f1dfc3484f2d996a163455e8ab50ae62aba795c6290c4e1672794c6911e4f1dfc3404f258b1e2a0a791c6831e433b5c07142478102163c34282470d93197c3644f1d800a0cca78dc53b18153c4602b805918313c3e60d815918093c060a2894a9d771e343464ea380962ea604089559e0219aa358c22d12a9048678e86b1024218b4314823d12ab08cc10f491581021a0432c82e50d6609fc0de46b1846e24545e58c5b0d622ea461d46b192aa048410c8c7f122a2f2c046821518de316c0bd8f0f05ca316c2e485bd04fe0a7c0de8f110d621aba494cea3195924564aa8121042a31bc62d817b1e1e3aec096812718563c6c07e8c11122a0a140ac89289e373aec0968127185617242de8c3b05ca04bc14f80f917f13c3e4aa8121043231fc11b81d318b53aee4aa8121043231fc7878bcb03ce) (ReplayFast.packedGroup 6 0x31bc1188c5b1fc2311a170c23902b608bc17085051e7208d46248c5d1806221e0ea865985161da2282c2e3192a0e6c64b42e387460e7464f42e182b6015c04086810efe1bf417082e3092312841fa815b00ae3ce411a8c49040a300a171c23518c50b8625083f5134240a2102c09d05163dda008c5c50b7a08141708cb905c63b7c64c8659111200446438491023208b463c82371ef2315c28d8507110d124665c84910756015c0bd822d0a0e23ac0da40119112015c0ad82bb00210dbe31386290b1e168452985731499004676f8cb919320eac040867d0f1a1a043bf86fd0cfe1e3c35d870f1952004419984fd19690046173801106de07e41b985050ad60ed232cc20505c232e41718edf19320eac02b8c6b0462315c2838ba50466321c0ad8658974b0b84635808d045231e232cc23118ae3b7c64c82290cb223ae0ea8c7885c70b841718889811e32a2420cc57197217142de8c990a07146c225c507148d0b8e10282e1197232841d382e3190e08cc635853b0896124611b8c5688970b841198c6b00ae04541168c7903aa23ac48a849111110b8e10282e119720e9c02b815b010219fc3c7869b0d761c14171823118d614ec15d900103f2003408d42e3840a0b8465c83a700ae056c040867f0f1e1aec62b82e318d614ec15d817b03f10b8e1708c57040a32e41d3805702b608a463c81d51e0e163465a41c185b615bc0e042e1840a112c42082e305c2140c0478a4b846e3212281c841040a112c17182e1108e0eb40ae8057010219f434086850f1a1dfc39e870f0dfa1d94525823718e2403c6428ba70b1e140c2be4a4b84560b8a281ca4b0ad20ee41da848306e60cc4173836e85c3057402b82bb1dbe0b840478cad0c82140c0478edf192e13f465542e1875a020434187630dd63fc41704a4b86660cd4173848320060dba170c3ad01021a0c3b186eb0d021dfc37e867d0f1a1c3c76f8c9d195a2e9c17045038b8a16f428142e39082112c10282e319220814225884105c6211c1b882f305ce3b7c1d6815d00ae020433e86810f1a1dfc33586fd149608b464590350a0e312c627802b03ce013a525c205108e403c79e8c4c85c70dc417385bd1dbe171428d83ad02ba015c15d82e30102023c7b78cad0c82292c2838c5485c716f42e2851b02ba1a0c3b186eb174a19041718a4b111e06ec7b34ba58d061d8c37586810efe1bf41d68c5b193a2e942478330992302340478c85045a31da645cc8118a229046394ba7891e121c19883b305ce0dcc1b7484190822e9c118823718bd2e9e1028841108e0eb40ae8057174e08cc114900f189a31c4283808d03aa1962423c12119152106225836d06e20dcc17388410462211a420c44b06e2007c5d3822903f62104046808f18ed210610285bd08963b7c2e2851b06e20bcc1b683ad02ba015c040867d0f1a19ac64886410c56189c31483990b4201bc4208117149e292c2b48a529923316c63f8c9303aa3e3a5d3c44b06e20b9c1b68373108f40348158c668a0b3b7c31386290b361412421c4fd18d9210642388430ad221025d2c28105c514f627f8ca28a0b293c2e285bd14a615a4281c5151495114665285c50b7a1412225c20508a6112c22883ad02ba015c64f808f01021a0c3b186eb0a06319429e8c83046e08b46298c751483075448a453d88a6327c65286270c520aec320853d0456290229ec4530a7a3292282c51b1ed6292a281c3ad00ae057464f808f01021a1439e8765194a2e9430a86270c5208cc11882291906314c2d08c750c82163c0ea857d14a615fc78482b905661414281854d1d5d29062d08c750b1e294a32ecc9f0c56189c2618c350956290229ec2bb02ba19041718453048b0a046294205848a081476f837119320bcc648802b1952015c047839d045e08e411d8c7918ae321c0ea815b1d4508161228ca1089a11545d3865d00ae1854654808f073608bc11c823b046a31e462b8c8718d607540bd815b036a020427d867f0d02160c3c7877f0b0a1aec3598f0903f23c5c10282010a7a3fa281bc39b1e8140d61d48f46a05f02340418bd8848b08ec2298245201e320c642836d06e20dcc173902a848b08e4117844b08a2114c0ae865d00ae40bc1228edf06da0dc41b982e705e640d427d85830b0a40dc62a8c77192e323c0ea808d075200ac751503782ba015c047839f010219f43c6870f076940d60ae8057206a315463b8c9703aa02341d48658a06b057402b808f073e40ac6288c7302f640ce0ea81b4848b18545d28c9f18ea314c047839f02f6075404081b50cfa19fc34084fb0f1a1e3c3bf85830d8e1aec3598585048a07e40de854d0402133c7f4502f88a608d48178f848cbb197411d9033190d40c62c282488cbb40c402b903506da0dc41b982e70476321432e900ea06b40c4229823b190540ce15d823518d540c615d9031046a4032818c2bb205f114c814836d06e20dcc173902b205b08d4633502b80ae1976047865ca05308d46325027857614ec513502599720ff4608502387423dba810cc0718163fd41b2501f800a013280ec6830ec61ce462f8c2f18d631bc32084950956319a7ebc6411fad406e3208a94a0331a1c040500188ce0aec30a853b08a611547fa8a4f03ee07e41b08ba70c7e0b3c8005017981e114c60550159972114c3b7501398220e9c60550119f0a))) (q (q (ReplayFast.packedGroup 6 0x325c78381d51dbe056464f83a7122a32361198c66949708b4343488b8066211c11d8687806632141b7c03306de08e442383a1046e1a1a421c42d08250dbe1b38011093a128c25083f50066189c314836f108e0e84343822d0b421c4c79c88430b1e292c0ac8119180207544454a4b8b1e0e8402b8fc494931c3c1dc484380ae04546258f0f180a02741428f768e27189c31485a10b8a16f46288c730a3607542c786b88d0f0d9c00884a107ea00cc02b866f99023ce4603809d02b2140e0408f2901c90dbe019822f06ce08ec640836f1dbe0e6c641436f86ce00440198057189a320463881d51e72301c0ac8fda86cf00cc1b38a4b06ce210c019801100ae0dbc42383ab11121bf43bf8681010204642de832d0b8a146c313862918aa168428382e286df0d9c019823b19090d9e4218011093a128c25083f50066015c1ce83670472211c11b8c710b1e0ee438987150efe1bbc37e8687066a020408c836e86cf0e744218011093a128c25083f50066015c62788470a060464040866f06cd140e2de832d0b8a146c2818a48989f0e7411d823518be3134638817b03aa313c7fb8330989f1be4380878d0e7a1c3c35b83b9037e161427d858291df10b426348438456210a475c4fb11dd210e0198843045a3212444c3ab065a12841fa888905ce0bb41b88f6b066922261d58888908700cc11788471086141c1168c4c9087004425083f5093a128c019832d045e211c4218367075616f42e2851b00ae23ac5244ba384523122524c3ab1e3a23be19a8eb907710d9e1d5832d0cfa1a043c6877f0e1e1bf41d98331066a0dcc17383671ed5210e019832d045e211c1d585bd0b8a146c008849d094612841fa805705da0cc437c86fd0f1a1dfc387868107720ecc1ac884311d7046404048438b0a293c2b782e28d732384473857311dd19be340877f0dfa19f43c6870f05da40dc198850707ea312c24d858f1955140e283836f18950b8e78e8a4880670044019808d011e31dc1dd82bb05c608ac7b782d9090217242de8c9f1eba3c1c62a82a3051608bc4e4853b19590b8e00880330116020c0478be1011a31dc1dd82bb00920cb424e822b05c60db461b838b09720d32171c22f193e32b429d82e2877708a4633417f8d361aec382817e85c70cb42e285bd0a063152019c84305760b8c1ab88eb189e00cc7b781f9874208e43b7403380220dc41798edf191a2e8c24e84a305ce0db41b983570902015c30a8c51191e159c1178c731ede07540bd802b009e19ac336866f0f1a1e3c3bf86af0d721bd438981bf03f207cc18283070776133c2a6820108c614740194c8f86ae324a627c8eb05c6210c1d5839d195a08e41b882f3045e315463b8c8f03aa00ac027866b0f1a1abc65a48eb85c600441b8849d06da0dcc17384a107ea015c0ad80810cfa1e3438786810efe1bf419884a307663dba171c8430576056c008805711d612841fa82e3189e325479c8c0b013a039434987630d7a3b0411c8ca50742327a760cc0b05b217242de8c53054605ec14581f9139a1da42bb81d5194a08bc63a4c4f908623ac15d835b144d23ae421815b0022015c040867f0d021e3c3bf869b0d761c1434888eb1d8205fc64a8f39189e302a760c8eb00ae056c04086810efe1a4400884a107ea2e6411c8c8b1d82081464a8f3918152e6625083f51ff62e62760c011093a128c25083f51086015c0ad80810d021dfc348867f0f1e1aec33e878d0e1e0aec2408c8b02f607e41ac8205173208bc75185830b0a3b04783cf5d18193a8e27d81b503aa2e760ee8c7a9733327479c8c10840b056c02b820491d7210c02b815b010219fc3c7869b0d761c14475817f00ae056c04086810efe1bf433e878d0cd6407c19984fd194505fe15d815b00ae185422a844d1fea14ec1b081f903ee293c1b98559001a05e40bf817d03fa18fc08d812d059e01847578b99173a2e9601e807891d72e94475823919492e965d2884300ae056c04086810efe1acc4758c5318ea075465ac2811e2d32ae25183b8974b23ac1178ca491d7210c02b815b01021a043bf86fd0cfe1e3c35d869b00223fd4444484382b6004402b884306ae23ac5d282351ffe324e811876e974b0d5c7c28a53873a319a475c4a107ea0dc41738edf11d608c411480810d021dfc37e8331174a3142475c49d09460dc4173836d06e60d5c7c288890df21e3438783b318cd210e529884307420e9c64f484394a6056c008805701021a043bf86fd0d2223ac1188c6510862ffe6318f39189e300a421c23118ce210c81b48eb94a60044526822911d600440ad805701021a043bf869117fe322e6288f391802313e7fe84a0988f0fd40724bff81021a043bf86910cfa1e3436382d909420fd45d28f39174e07545ff824183f607f41204bff8d021dfc359867d0f1a19ac0ba8183037a0a2c7ef8bfe974f3f240748c04974b19f43c686c70cd631cc0ea824103fa07ec0c18fe1188523ae02b815b01021a043bf86b30cfa1e34335832d11d6314c7b58c7503aa3d2a475c05701021a043bf86fd11d5293602b815b01021a043bf86fd18ca31245d28c631e7229346014ba58a0e40dc6334a5380220b846528edb18de08c462d815b00ae0204340877f0dfa23ac64e8f3918222936250809d05160fd47bb48eb85da222619883f50941141633e878d0cd6) (ReplayFast.packedGroup 6 0x4402b811d108e31345b0858f1d82075427d8f09036a1a160fe8f92823b0d8c02b80810d021dfc348867d0f1a1b1c1d980330c4e18a42d08505002204742c78497049207546458c56823b0d8c02b80810cfa1e34335850507661dbc62d81d5000b013c02b80810cfe1e3c382869b0022008c0028001004a0d7c08e868517ca0dcc09681fd00f12d864238c8118be163c76f8b608e7331bc7e38c988d0b015c2bfc1d51e15125e2c7864116cd12562e285bd193a146c76043b38066189c31483630b421414008805718e231cc63f8c9502b63b7c1188c750102312c340877f0d22125463c8641189e0eca24ac4a108160fd45d343b382b6015c04086850e7a1d9434187630e7219fc3c7870506c6004424b864107ea12542bf83b107660d7a627cb650ad22d9a1b1c23b047214141b1815b02b205746408c419e72301a1b1c505189e00cc008805718d232046268edf046a07546418c5f010205ec33f8ea30f1e160c34d87050b0a3c240fe820303fe2f6c620803d00ea01c41b9812d06c607c408f4c69989e015c040867d0cfe1e343c7866b0d361aec63482bb1d7131a665a8c4f8066015c313862918e2056c11a823918ba312c0bd8ea311d716942c14505806600442e285bd0c4e18a419685050b4223ac11b81210a363b046348c4b0a0e29267a98b5a91d700cc31386290a0a16840088c4f04623254524815b02ba211c250849d0b1e3b041fa84a311d529262828c4f0462004401986270c52168464a8057010219f433f878d0f1e1c3c3828cab108e317c2c78a49076a401c6414cab8a0a313c1188057010219fc3c786bb0d3619f43c6870f0cd6004401986270c52168464a8cab05763262655cc6f0b1e2d9c1dc8641094612746354c4f8066189c31485050b420cb400880570b8a16f428d8c4f0102056c4238ec118e1313e19685bd0b8a146c31386290b4219f4340878d0efe19ac37e836707ea12846278cab1d83163c6344cab9d82316a627c32d0b7a171428d8c71189631fc63c86410a0e2d7a282c23b006608e4282815b02ba128424e83f50946313a282c0571956020433e867f0f1a1e3c335869b0d76141475c82bb189a3b060ea80509d7300cc31386290b4a3262282c0570066020433f878f0d3619f43c6866b03de00447e18504995732ac65ac23500ae020433e878d0d8e31240ea8f9b000532ae019823518b92d86641853b16c132660088057024628f4000800d009e08fc0f94c959f8631fc51d8a3f192715ac51e4c8f98f20ff46024c6996ce2d842b98b5c919b163c0f388cc806708ac0194c618576190451f4c438942210c24e4ba3993231ac65c8edf05763f9c6504b999f6a05ba524c2ed06c9251e013804c82bb056c0ae8c8691131e343358050806708b4019436f9e4e0202019c03306de3212337c847189a17142de832d0a0e146c5ad8a3916be15ac1148b5d18be092c0f8894686df00cc00885c90b7a0dbc337822f1112325c76f8f390546404c6568f7b051628142bb8a0091130eac656466f845e0eb465c83ab074e3fbc65a436f82b6015c1b7822f01021a043bf86fd0d2219bc4448c8b06de00cc0ad8057045e0204340877f0dfa1a44337888909420fd424082051e0d19be25083f506ce2e621b7c03318aa00cc117801106de3b7c65683bb057628ec7eb8a3e876717142de82e70a2e0d021b7c033002217142de851b196a32b42838a3916be0aec3208c4280670ecc1b78c4d0066004402b84a1093a08bc1fa84a3108e19bc2e285bd065a0d9c283851b0df22d7c5ad878d0ad629224ddc78f0e090dbe1b783b3873a0e841cd822f0edd0dbe0ad80330022015c25083f5045e020433f86810f1e1dfc34d86bb0e0a1bf4348836706de2e646458edf1e720814810822914990dbe25083f5045e015c0ad80810d021dfc37e83670cfe1e3c38286bb0d3619f43c6870f0cd612742518c51193a0ecc1b9836f06da32521b7c01100ae0dbc1b28caa8a0b402c09140338022015c01989150a0a321c6268c8102ba3b7c641822f108e020433e867f0f1a1e3c3358705191e324a48ac39f07363cd2282c033002208bc65a850518ae316c3208a3f05762e8a282c05702b6020433f878f0d3619f43c6866b02b6004402b89bb0a0a0aec09180011229141634187630e7219fc3c7870502b6004402b85051886190424a84a704523e14634835f06860dd46304cb5993232743208a3f057632ae1148c628007020433e878d0cd6013c00181b499270d94648c22918bd323e0028fcd009d310e1148c6a949700fc03944978c82125a4ddc67d0f1a19ac002891583b2013a1b7c15b00ae00147fa804f18c6073c1098c428067004402b85c50b7a0cb41ce822f0a3600cc6438c4d108e0574283808116be2d6c33e86810ad61e343bf870f0dfa0ee42458366806708bc1ce801100ae04542e485bd02b6020433f86810d061e3c3bf87630d361bf439c836707ea0dbc1b8801d045200cc4dd436f8d021dfc37e867f0f1e1c142de832d0b8a146c1ce801100ae0dbc19989151ed6141c1b28ba2922b1a043bf86fd073a00442de832d0b8a146c1b783331117316c343c50119750dbe176832f194232943208b5e86cf0cb4198833505ce0bb41b88f6b194900ce14d80f4802300cc6488011046e1a1a008c36f06ce0044240888b0d0e292c02b8c5518ee)) (q (ReplayFast.packedGroup 6 0x1c1c0088655046a15e463a87b198a6221c6054707800a16f42e3815f02aa048c5fe84a1093a1bee25c84128cab022c0468f3b205d15e617683a300b604ac04b8f0d010219f433f86810f1a1e3c3bf866b0caa1a44359853d0af21bce6008f7501c915e609580a5012e3c340bd8013004e2fbc5f381d505163c5a29ec12b014a31745f68f6d18910f0e0028c2304720bb41d18011000a306c0468c1703aa0f0c25083f50662222437c43c3800a305c0ea8235183205ec1d1805b011a048c04081b50cfa13ec3c685830d8e40c2144c94717d900460028fb3045e004460e884702560074144853b1f3d0a2664880118456001400882891dbe0c161b88c21003a04aa144c011045e00147d985c90b7a0a24786812b0546025c114830509420fd41b383c30a76314c605817b0516039c34987630d6a14f40e143c39e1a3194601815f05190d9e6088c6f18b6057c14588c90d261d8c35a8f1703ba32ea182c2290256025c78680051f66048c047828d1f0a3cd46298c0b02f6190414589cd01c607c4349890f0ec6092c35a8a170ad2070a146c12b012e3c340028fb300b60e9c29d8c4918060a2c07186930ec61a0c040808b010630bc7898bd2811f0014091812b012e3c346378cb9119201641d686930ec61a0c0478080851308a44d54011845e001400884a107ea0d9c1ab836d06e20dcc00e82e705e604ac60f8c2b182e3da401583ab066e1be437d87010f1a1e3c39e86f30caa1adc1838305045200147d98549099a2e6c30a8f11183205ec7a18f83002607740e7828d05120f0c7ad4367802212841fa849d065a08bc2de85c706ce3c344214367865a19840028c2b182e308c4d5850705da084c19b8c150e0205dc0e7873d0d6e06fa008c5bd045e1714196851b000a048c008835706e20074173812b1856309c7b483ab0c820ccc3d886fd0efe1a041dd8080802316f411785c5065a146c0028fb30b92171c3308011122a3c3415184170452125c02c83670a763dac6508c0b0c8223321b3c12b012e3c3400281231822409462d828b1eee023e04580830e0d0046117832d0cc200140918fb30b9216f404780111e1a04ac15180970452125c2bc805901021a043bf86fd0d220d9c46483fd1e350046047832d0cc200146158c171846141c00849ab800a3e4248ac005184923361fe8b40892f16f42e2832d0a3631ac2828496919330443898c5a910b2fcc02c802713551dbe0af8c1118161ce629d8c028e270a2c071470798763c4c5f24579800a048c19685bd0b8a146c65c8c6b18ae303c02c850702f60a2c2bc8a108a0b31bc2838c48892f31bc6248c030c820a2c50844958a0230a21ddc0050116020c0478c3717c23c4c61243b386620d8e383866a8247057c0b18c0f1e1a309a008c05b0cbe40da002c005011a023c63b822d0021047662688470b8a16f428d8c810a0e2d6a008c011000a0234047811d0b8a16f463b8c85195a0eec15d8a3b147e14ec2b98c9f14723b7c115851a823b0014047808d045e31da002c12304760012019cc75074a31e2002c0110066125c0028495023a3e5c4238edf0756325a170cfa71fc500ce002811d002217242de8033075a09041d583a7202208c479a8c971dbe3ce41518fe3190509062e485bd108e31bc118829b1fc5048e002811d195a0eac1d38f868067001411a8c5f14a63e141ab83a505c231aa002c011076600140198121046e048c0f380490b8a16f444288d1119615cc0f8853b0ad6232476e8edf0a35048e002811d191900ce11d8005823a32140028123023a00cc00882bb147e28ec31386290b42324c65640058246047428280570766001411880810cfa1e34363801118de079c5478a950ad60922091c239000b047428283b300ae1254040867d0cfe1e343c7866b0d361c4c0028c850022047415d8a3b1ede048c7be8c5a82470474282805700220aec091800103aa012a002c11d190a1c4c08e850500ae125404086810efe1a4401980110c4e18a40028c5b19160d8c62b40058e2604742828057092a020433e878d0d8e0ecc01980110c4e18a40ea8739048200143b78b650ad23d623b7c56f049100161d981d500ae020433e878d0cd600143b747398e2612540088c6f1f0a0d5c526901b17450906040867d0f1a1b1c0da817504811c4e08e84950066004438941fb83f607f478447138b7a1714196851b0c4e18a462a85a1195a141c5248b5c8e0b020433e878d0d8e07547518f988a0b056c6424495892a04740088c85092f0aec50f4495823a40b21d9c11d006631da1b1c6410b3a2d942e285bd16ce15a428b8b5e823b00cc3138629023a0e741d0839b0ede07e411d85a507420e741cd876f122a00442e485bd046a3e141b18edf1e72320c62982a318160aec14589c286c70e6c1ce83a10ede160c2e285bd0a31047601980110c4e18a41b185a1023a0484466850500660d8c08e823702421c4c62583b3046631721d9cedf18ea004429d8b9d1195047601986270c520d8c2d085050022015c1d9811d04622d840ad80810d021dfc34884950b1e125c51e8ba305762ffa24ac363023a08c402b80110a0a00cc31386290b420ecc5b0815b010219fc3c786bb0d3619f43c6866b022a1ce208ec3b30066189c31483630b4214140088495023a056c0ac8c4102b904761b183b30066189c31485a10a0a) (ReplayFast.packedGroup 6 0xc2e285bd176e2ef45e08bcb057614ec51d8eb51e72146c2258bbe809f327c0498c34800b000c5dc80fd000900ce635800988a60b82002cc65045e31bc1d38c191e2230bc0048004804f03e40a4400998de0e9c340877f0dfa002479c84a118c60fd41768505066d002663783a718d6114c80e40058102024c6334003800608dc0138f150006001400482331831002600480051836305c0ea80271dbe30841ab804f00fe01ec001806502423da43298f42804f000c11980330256005400d8f0d0012000c0028fb300ca0484047807d1e2606bc4298a15035a0984013853b04062f7a013c12b012e049c0968f8b0012013c03d8bed0a7a009c05d407d809e00147d98f210a763e02027c003077608dc0278f15009e002476f8003000a305c6108c1b03aa01f409083ab0a0e08cc7f5404f800608dc001804f024608b432a4123811a000c0028fa8809f000c119804f0012000c0028fb300920194090808f07560e9c7bd85750ada15dc7c281d5111e07c476e40658476000a027c0030466013c02c805b18c9013e0028fb30012000c01982330476023c09080810cfa1e34335853d0a7629046294033800608cc11d89aa801308b4001c00500063074095801d1f3e00140018fb300123134008c23118be14ec11c88468013016c00280031f42307409580a517e2049c09680110caa3cac6388f6d0cda1e3c33b800902a630cc6428f1317b60dec03240098022000c63880051f42307409580a517e219547b6866b0f1a1a3433e805b012e020407283a507ea12846434003802200140198edf000608c411c800900f601fc09184a106e20db438383f505ce0dcc7868c1b184230ac1988c250df23adc0ba40099dbe001418280091e2a013a0bac58f0769013e0028c1b17f63c44615808d07560204340877f0dfa0dc4173833107ea0ff42508c26801300147868c1b1e2230ac04683ab010219f43c6866b06e20bcc7ea400380663b7c0088005000601ec03f812309420dc438383f505ce0bcc7868c1f1836308460b802b03aa0ecc0274003802200cc76f8357000a000c79b8c2118a2023478681d5110d000e00880331e2a01f41ab80051856306c60b8f69075602340ea80030ca600240df407d9dbe001411a8371003a0bcc0958c1f1836308460b8c19005602340ea804f0cd61e3435784951e8500ce0028fb3006605d411889ab1e1a1dbc0198175046226ac09580a50022195403e818317e63194013805912aa02040fc8c9e830700cc0ba8231135604ac05280110caa016c0c1808103bb0e9c76d4183800a3ecc118867d0f1a19ac0c1853b0511060e33e878d0cd6251c5fc417580fa00cc008800502ea3c34093818302be05540918bfd02e212720c1c011006601f40ba86551e1a060c3d88f36830700cc008807d02ea00147d9818303de07741d3835b048107767ca81fd00b604ac04b8127025a195478680810cfa1a043c6877f0cea19ac34881dd03f62fac0318bd1009608540f041fb80b60f0a0eecc050e26312a0c1c12b012e3c34146836682eb001461589ab1836308c6108c1700b60e9c0ba815f02463ce45fd417583aa02340028fb3010219f4340878d0efe19ac359818317f60a2c1b781bd0ad205d40fd418383aa0234002818301463db45f44183800a3f840258c15004600ac0c1802105e2307a03ec033002200147d9807d046226ac78686550ede26ac09580a5065a19840ee840b110a3192205c12b012e3c340028fb300b607ac04086810efe1a4462384a083bb26ac09580971e1a0cb433080051f66077402d80810d021dfc34881eb081614ec81280e48817402463541eb8e7230420eecc651816328402c83fd0a05023e63a8c5d0a7631fa03ec32d0066004403e8f0d0e0e0044019807d0b7a3c3419685c7188600cc008807d1e1a19540958097065a19840f580810d021dfc34886f30066004403e8f0d03d604ac04b85c90b7a0a8c32a832d0cc2023c0ee8f95078707f42bf41eb8b8e16f419684170b8a146c02d8ca5181632847b583fd0f5d077663a8fc9180a323c02d8f76811f01f47868655065a19842bc8497011e31d402c817b1ed640ca03ec32d0b7a171428d8661000a189c3148c2b1836308c60b850700fa168461282e30b1e0b745c7407d8a0e016c0028c1b03aa0234140836e806708e41e1801108163c34093812b025a029411a803300fa057c0aa8c0517ce300c5fe80271e262f341018f7e806700441e1840b1e1a19540958235012e00cc25083f503ba31246008c5300b2039434987630d0607ac04041dd8022189c31488eb006612841fa80110786102c7868655025608d404b84fb03ba07544218f4300b205ec35b8ea30e7a1a540f58c0b051603aa0f5c5c90b7a0a8c0028fb306b63f8a0eec0111f92301463d81dd0ed100ce00883c30816195411a8033189631245f58c5700b230f40408c590cfa07ac4a2403380220f0c2058f0d0caa04ac11a8097003a00cc0ea884311121c1432c8c0a91133f442c148878cb23022382c17b00b213ec7518f43074a1adc607873d05162522019c01118ea31cc7e48c050066016c7bb870507ea0d02421c65918051c1662e803302f63a8a205c0051836308c6108c17011a075438284a108162fec0af86588e0b001411a8c1902f6016c60d808d0246309c77b8704878708e419683c31e1a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ef202fc027000a189c31480090b4217242de808f00be048e14d816d0b1e048c62a416d94522af416d89de82472ae42b5828113c5017e2e485bd18962e8402f408f82b6015c63f8c5b195a0e6c04a80810cfe1a043c7877f0d361aec3598123011e074c49486850379048e0018bcb02b6015c6378fc702f607cc0fe820317ca3d34780812d02462fe20a5ca0f0ae6284a05dc00317722f0c15d853b1f39017e14d82811fc6113422a861500be2ae203eca1f144e114c29d8cb88013189c00280270c56002463a8c35012201f408f8ca080fb30d4652815b00ae0eb43208081152a28b433e81170f1a1a940b684ab193d01ee2b585a114510026002807b00fa002202fc5390a6626fc02f89e280fb18ac313811e8013001401385c50b7a145c313862b0c5216842618009187630e461b84531d81002631386290b4201f40048f2c80fb32b405d8cb880f7189c3158009023e31e2013c2350b9216f40138c6505760a6c12289be806702541cf8080804f00140ad80570b7217242de862700fa009c62a8c4918960e6c04a82bb006601ec24e84b90296060c0fe829b0c1e3c2c4df8175855228aa0a5cc4b18923154316862b0c52088c1ca8bd106f6080c489407b8012315a019c02718920aec3158627143e114c08f8c56804f001403e80270066052c03d8175030506d61cd8f72830700d431585c50b7a189c3148075071e0d140bfc5a50a32160a0bac17b0576056c02b81fd03e61aec3c782810dce3f7203dc4a107ea056c02b8c5d18ce025403d414b89420fd424e84a3090218b4315862904460e540a582bb02ea31dc5f082031236245c1ac891282eb056c02b839b02ea2f6404a8081040a1a045e6877f134e2f720bac39b02b6015c044837b0d11052e25083f502b6015c62e8bd318ce021c03dc39b010212443408c630efe269a019c15b00f600cc15d817b001232a41cd805718f20254040867f0f1e1a6c35d81f303fa3d34780812d17ee048e04d811a80f718b4315862904460e5403d82bb0296048c63b8ca90406114c48b414b80122f8a091c37b122628bc101845318f101ee2e485bd17a631ac633845306f628bc56c82db0536279a013c00500fa18ac313807b004e047e24e88ef0941009e0ad8057023a0aec0bd81230cfe1e3c34d86bb03e607f47a68027025a047c08d809d202d048e0908c77186e32a40488fca82430e6c0408095012630c2013c62d0c56009c7a6411d8c4e18ac2618c2f18d6319c05dc45309562a2203dc6270c5a18ac2e485bd0c520e540a580bb093a12842638407054601ea05dc11d057602ec2298a1e823b189c31584c317a630bc6358c6706f612ac52d407d82b6015c0018bb717862ee45dd809507360aec0bd80810cfe1a0c3c787630d361aec37581f303fa080c0ff8bab176a00f403e8f01175a01c404d812d023501f615d815b000618ac313807d093a12847ee84c70516101c5d7407f888a131a03dc62d0c5618a41ca814b023a0aec03d812105163154616807f17a104865fe8c0d00fe2f3208ecc67185e31245e98c0306f604c414587e481772f8c61c8ca900ff04c41bd87f080fb189c31584c300063ad45e38bc3176612ac51b407b9392270c1ac89c080cf07440da40058452001202fc2b9056618fc75740139ea2019a002c5c50b7a00141178f9102b605640ae8c83189a317c4238c071e7214ec28d8c81023a141c08c8a46800b3c442e485bd000a0a8c1178f9100f601f40098c83189a211c603853b050a02740bd832d1402403c25083f501d61a4c3b186b5038613fc64440138b9216f415182bb0026314c6058ca502f6027414589cd139219042b98ca10386128435b83f50e7a1a5407540138b9216f4151801300470a0405d40138576270c4e4835b08a607ac29d835d013a316c65c817b09420fd410280eb0d261a443b1877f0cb61af434e801303e6046c011805f03fa04b40388be480fb01ec11785c90b7a001415185c50a3601f46418c4d1902211c60385070a763dc203ec5bd045e171428d807b1f22172400282a3057601f46298c0b194a3dac14589c680fb01ec1178f910b9216f400282a3057601f42de85c50a3601fc05dc283180101fe1458c09182207ac225407d8b7a171428d89c9138e14ec62d8687193901ee1178f910b9216f400282a318be31946248c0318de0a2c1d3807b065a01f425083f5040a1284202849d00062ee431586270c52319c263808917a601fc1a2838e80ff00d40b8807280fb31ac8068641140901ee6378b9f0b8a16f430a8c630a3614144e389ff1422283415c82b308aa113431f85390a663aba032c349071d0016002822f1f22019407e8005045e3e4403d8f39065a01f4641900f108e14ec6438c330c56189c2618c8509562d3a03ecf39065a3e4478882bb00fa02ec03f8f3481770aec79c832d01c20e9c29d8a3b08a605fc61c878f0cfe02040498f0680fb3ce41969015197218ac313807c80f7019407e85bd0b8a146c032862d0c5601ec6418c4d1902211c33785070a76291c08b8027107901ee3158627057601ec65284510c8202ec650407b8c56189c03d80bb893a128420384c680f70aec03d853b149e1904420407b8b7a171428d8c9d1972114c03d407d898601f4656408f8502316a03fc6410cb901f615d8c61146e12ac61d407b857631844458a3880cb) (ReplayFast.packedGroup 6 0x175427544918baa138a22ac5d509c9013e2ed804e88a31e1c3bc444d8f0e1d52225c7870e4510a63c386d088171e1c3a542458f2a0912202c77f0da90fce3bf868a87e31e347f643ef8de21b921f6c6f10d9d0fae37886c487871bc435143bb8e8a1d0a1dbc7450e610ece3a2871c875b1d14386437b8e8a1a821b7c7710ec10d9e3b8875686bb1dc4385435b8ee21d320fdc7a103f50cde3d0875a860b1e843a842e38dde1d9a170c6ef0e4d0ae6377871485671cf43b2428d8e7a1d62145c73d0db10a2639e86ac84fb1d8c36b427b8ec61aaa13cc78f0de909de3ce862484eb1e6c31242458f261892120c7910c4908d63cc862484331e5c31242158efa16da102c77b0b6d07ee3ba85b683f3186c7dd41f38c2e191a0f5c5f7085107862ed861283bb176c76141d78bba13ca0eac5e104f107462f0827a8387177c1f641c18bba13c20dfc5dd09f106f62ee84f4836b177427b41838bbe0fca0bfc5df07dd05ee2ef83ea82db177c1f8415d8bc209da0a5c5e104f9050e2f082748253176c30641238bb61842001c003178d04860018bc4823f000c5e1411d80062efa08cc003177503fe0018bb88177000c5d7408f80062eaa043c00317910206327863c80f71dc4361406585a2159410f404f886617dc305402d9f6a05a2013c565071d008e39e86ec80270564142876880231bbc38440098f1a1a62002c5c90b7a0014786804f053a002463a8c0b1fa621b40f48ca28013001408a85c90b7a3c3414e81290026004400280091e26004c5ed812702762fc401681151f42013c638812d00b617242de8f0d053a17143138629189a0a140e9802318be08d4423859d0a2e32242c6814b142d008e0438f17040619ea009c0051e1a013c0048f13024e04ec08a85c90b7a0a740948fe306b60d64011801301020a0c01340138c5a18a4118822300b630145f38bcd180600b404382031262244416e80128047001408a85c90b7a3c3414e812900123c4c315862900460e540134009800a013c004807b0b9216f4786829d022a3e846388065011e3132032c28503a621b2004c005009e01ec03281150b9216f4786829d02520024047c12b1e1a17142de801b014a072c0868239017501960028f0d0c5618a4040814300c90206315862907290196032810c80f7000c5de8f0d00062eec5e78baf1766057c7c58bad0132000c7868baf00b6049c09681690d521aac3bf87630d221a0c072808107ea0e942508bc680cf0264071404f845608a4002804f1e26045478685c90b7a0a8c315862900ce3e846418c4d17b60a14642839506f632240ed886e80cf04ac04b8f13022a04a47868023045e18ac314839500ce31946528c0b193e2f7c02c815f01c60e840448f30804f009c7f1404f800a013c6418229022a3c342e485bd054604a462f853b045e211a004c0091fc5013e11480051e1a17242de82a3045e0454094807b0c4e18a42cd8f0d0c5a18a412682250286013a03dc6270c52166c7c580fe80cf3f8c0f5835900f6273a027c08f18a63e04632804f194a3114651817b00b23e2427f8066811f016c0f581dd02be046429d8bf919660264047411982be31246178c6f18ce30fc636828b012613fc0e8836e81ff18b4315824d0432053c093408f80b607ac0ee80810d021dfc34880e300f70a2c624853b18b500261ac80090506273a013c359139d00266008281139d00160028231001208e47c8400980f6023c15d8027000a17242de800901fa0a7411c8119204e03fc605411998220a0c4df40ff9fa626fa05dc3470a2900260048005046208e40018bbb1782189c3148bcb0b4202ea047c027000600141188bb90c5a16e42e485bd0c4e03f4601829d020e040c799860f04ee278443682ab12bd009e013807b990600141188c5f001208e4423853b18e2189c31485a11f4a3212013c627001200141188629004e319415d8a2d144e08e403d8ca480fb06040d84027800a189c118807d004e18ac08f4027804e047203ec2390009017e19e841280670e6c1768f46804f0aec03e4009845600162e485bd0c4e18a40028009183a308c60d8027006630ac2d081228067306c61280031762016c60e8033036a057c07e8bfa80671a043bf86b3182e30747c682811e2e08d460c40278012308c0028c1b182600cc60e8c1701fe17242de802707460d6c6108fe31e720a8a013c05b004e017c612402781220554040867d0f1a1b1c013824880bf164c6144033800a002460d8c13012230740aa8c171846016c2e485bd184e3bdc040867d0d021e343bf86c70d660a6c7c68281049226fc4f1836f0b0a070427d85831855009e0eb8c288013001400186270c52015c0048bbd19063134638808f004e00cc64285a100be04840da405f908e31342e285bd02b2301c79c851b19023b04283811905c5009e6268c7100ae17142de86270c5200cc0e9802702b2301c79c817e804f12742518c85012a0e6c0018bbd036a19f43c6870f004e3c241db817103fa0dec02f403398e23134643815d00062ef402b8c8500660486340877f0d2203f4603809d050a038a047c009000a320c6388c3302a2313402b81d3190a31c46198091024219f43c686c7004e092202fcf4d17b5009e2c98c888013015c002800302b6009c004805f178231d46528c9f0742025404086810efe1a4407e8c0b048a)) (q (ReplayFast.packedGroup 6 0x76400940bd806202f2372c51d0dc91d962f688cc8ec71d943b149378a9226e23cec2c9126d1bd62ef879c8cf7151c37a4177805205da329c15f1fe51916230867a8c87191432145a58aa2194a1d3c55d0b490d961d3836489f3009427c44f783c213da346c4750d19211e23f88468e2b152438a47918a8e1e42367c2d30d9d1c8e28e87228dcf11a4373442f8c9610ba502c4491d792806213817a881f10d420740bd87ba02f24ffc181039527362e7829e939300e47df49c78082037a4e1ca1b05921fda4e0c2c90ff126ae23189aa93730c0c38a49ab88e211bc40549a7859a0b3c480495588ea070a4a4c5f30bd217bc5c849478bfa134428a4945963a0c0c5774063804a018a204c409094100b604e8131010a00b249bc4671df11f762e882f70f9b136401047c98bca24dc27140638106018c02547b38116012a016c153005a3fca35ac2d10d6906563d981950f9206643e64195832a065c3ee47b38f661f040cd87b4919311e416a864d119124a64e989d708362742372c4cb0e4615bc372491b8aaa124248bc47b02d904f609e8072922b118c1e083e08e1f1c3c25b491387aa1742487c47d0d2523be0e088eb8b9605b2466c56f0a11199e33386089193157c31e488f82a605ba1becce106fa32fa39ec73d0a111d7e231875e800f1bfc7a28ed71e92001c072488b899a152422a488989a2075a443c5cb0b7e104a442c4cb092121662f284e2908f15940378398908711a425948418ab6070241ec3bf07c10d8e17483628de30b5437846b58ac6069c35a81428fe3134428c47b18032007c74d817e86d30bcc1b447af82aa3c623d0c1e90491168e0af80991fe5167e2cf862f0b451cbe1b7872e8f3f179c304479d879617fc2e8479b887a3bfa3ccc4cd09211e5e2f286088da311a4368479589a207023c9c25b019207423c8c569099e13a23c7c30f0642008201fc03f00f11e36180817e8f0f0f24200477f88d2175c12a82db031d1d6e2a5875a8efb358c1428dea8ef70ec415047798e1e12ca221c4430ca110be21786ae842b08543bac3b307c11dc61ac8e988edf10fc0e146cd86b61b323b4c5fb00bd1d9e23a84250d251d9610481ff19fd1d8e67b82031bb11d8626684548ebf0f041f1475b899a07c41ac84f08eb30fb438f46e186de1b823abc23506b61242337c4cf0a9a07c433784ea8eab3d8424b418f8c3a0b1c0c747519b2236cc0988d068e9b199c1f1474b88a21e923a2c665046919de33b82188e871acc1f045ad8ba618243c18749048a16b422a473d8b5216c41ff47398c2e15342b982450f461cc20c7c54d03e2090436d82bc831b06340c785d0839f1cac39f84b2833b01647d14177839e05dc0ce47318bda125a393c72719b207646f3472783d2074c0f38cd28e47153c375471d8f3e1e0238ac4cd09c91c4e2cb86650f1119e65a2845880c719e4031470f877609d2058c0b102551c3602280208e17135c384c5fd0ba11c1e1d584fd06651c1605580f48dfb054c79880e88df3095c169815c8deb0edc3d4872f06de15ac27485a909c51bce0f8856b1c0d1bc623f806f029d1bbe75084e2888f111c0f046ed8506351a375c4cb08a91b9e1df841b07c51b9628583050e8d1b461df86d08db3122c0f986d789661b561dd87a88da3106c0f983e30e361e92367c0cd02b91b2e23a817a8d8f17e432481288d8b029409246c38ad6125a35ec17b0b96070235dc40b0ebd1ade2ad85a48d6b17340da46b3876609d2357c5f70ca11ab638c8749092216c41f046ab834e0742351c5ff05391a8618e869d879605fa34dc31d03051a6632684c68d270f2c0e1469184ae0752346c43902f51a2e19181b48d130dec13a46878bfe03c421a84108d0b1cfc25846838bfe03c421584108d030c74771467f89aa008233ec6390c66166a33dc48708b519de38d83e28ceb135426980208cdf0cdc120466d88420f84180839888bb118c22e4661887212f232ec24104a61b6c160465b9372182232cc2530581194e02d80550ca5195606d814a8ca70ec41c1445d87821172327c0150359191e285836704090db61b6837105e63afa322c16302c2354a321ce2302be356231fcfa300460b7a312c479029d0d8e015833306c6013230ac03500e5184e0558124872f15941cb44c5888a12fe2628631097d101e07a8407022504ee052813b0249184600b82d3002e06c412c815c8c1f0c5c1c742fd85fa0bec2e8460d85a6050a305c4510e5a115a2dcc257028516de365826c82370aec0ad811a8aff109c1e58efe8af3028c07a4575895e05aa110c185036108761108639043915b62a782448a8700f410d8147828e01c22a0ced109c90bde17b82f50ba114fe3248ebc854309d41dd84b085330a642e182a08a7b1af47e782de8a73185c7b2441581a210521b2c05b06c914ce1d28f3e8a0b185c7b144f980aa3dfa27bc5db1d99019e0a9806689eb187442c44f38c2e3bba278c6190a8513ae30c854089d3186429f445b8c36116a22bc61b08ad139e2ea84e689cb1754274411b80ae046a0fac05903e9018e02a806286c3016c1b0435f80b60d7a136c5d904d90f9e2eb83e687cb175c1f243e38bae0f8a271c6170c850af630e82bc88bb186c22e44598c36116225cc61b1d490b0630e82c0857f187415f43e18bae0f8224bc6170c8907de02c81f6892b) (ReplayFast.packedGroup 6 0x25ea100c5570baa0804122824117761dac19b859703fe3252100c2010ed61d243ae8761040e325264fc6091d5a1d8264cc7490e321d8464c83e28d0b0f1424183b106b21a1264ec72b08b11b5e36b8ece97cb19245f24c99816e064c0e8470f8b5612e235dc3b10e1d082e0c98142840313342cb820104161aec64a44338bee10ca4a7c94f0a8e15342a4895089cb0c042724c978892048a596c48709162cb2616c4871859325626684ea992717040914c918c323b443cc4c8f8bf2048a5aac61b0c322d52646c31718691cbe39784e8922b24546304c8b85fa0d02643c5d5177532161df8a7a882312742084c8386022102640c5470a9a24b263fc2a9120531ee11f889297bf1e8c5ef468588c21a1422b4c79847e165a1e8c3d10ba131c638d8c7098ef0d5c180838e98e331c41f14c758e421162639c0d703560742638c0b702b92456396871b12292f7e2f7848b17bd31be2458ad88ee70eec3b94c6d864206f2635c46f15c110ce219812298d30c641c74c67848a1e8c27147898f120d9c2854ad189a22b42632c33d06a5318e61d8a7697c313440de4ad1867a2ef24c7c55b111124fe5688ac2926724cc2ac854b127d24ce563854d126523f65f0898f11f931861e084b895872b0c235846115812b0e56184651601317e2d587428e131774268870898330c4c0da4a379832261a035c47f0ac201ac51b4c5d854e21da62dc46908c62d4a62cc5e7163d315e6298c5593c20a944514c5385560a9c4364c518556224a255ce871b9212ac7474c4f88c22c1a626c4d3038126a6267856909d5268e62689a90906268a626c48b090e26724d9c52f0a4e26ca625c56b0f91263e2ac898e9893312472d84af1b69312625484a71b61311e6d98e5909563982622c9df13ba1e444ed4c438bd617a44e94c418c3618645b14a8f8c3618645474c3f88d611844f3477b88d61dea61ec56b10b128061e58a00927324e42a5854d0a8e24ea61dc31d186930e661c854b0a9a24f261cc95b0ab22bca486c54d0a8e243261bc48b083e2ebc42c4c3588fa033c619c43f030530be6178c318a96153448e4c2f925615645304c2d891629ea615c3bd02f530a62b785230b29309e54f82a713ad309618e8c0e969f15845a74c2386460702610c48b083e1f2260fc9fb08ca27a260ec2ff06e110de21b81dc97ff11240ee4b838bee048a578c61b17fd25661d8806107051e7e0cd8ed28ecb132c391874706b63a84182878915b21d941fc879e927324e4578855912b11bbe2f6856f09161bba49cc5510aa624e24a7cb830aa6153c4a74b839706155c4ac4c1b8ab606fa2d9c2eb0b6609b23e8c2cb0fa13066165892e982f17f426c85d0966f123c2438b368fb31f643ed846713491f66230846d0fb13056756860898271fec23087fc8cb7174c32d466188ea1982608c46708da2a22606cc0d153d303e2ad879497f715245fd46618c9a1982606c46d10092b6e56d846b08da203a605cc0b14b611cc3fe4c0b88d611b43fa4adb95b611cc417498d9816263423987da981711ac23687d48e831d043cb47758eea1d3a604c19b0332213a5eecbdd0fa52fb61668bec97d711c45f54bdf97be138a603c557125530162aa83030e852e8e5d18abe9807118c2348a88980315cc2f684e297ff0f043a14bfd86061ab2568c46308de11a45684bfb8a9a249a5fcc2ab11351c0623b84bc851b0a343804bf78b6a09b25f9c48b09c51fae23487ea8cff06fc0eb83270cfd2fc62fe829e97df17dc77948438916210a3a1c5d70e852fb616587ca97d711a43fe4be98bfe03c42084be78bf60cf42064bc9979226225f2c5fd02512f8e11a836f17c52cc620e842116612f8e267857309d12f862a6854b11f12f7e2b3859a97bb0b3c47b438580c209d41d68384903b29b423687f6901b20345ee880908d620725eec46d08e62b0a406c46f08d211c44064bdb93562f6a565c82708e62b2a5edca5508e61fda5e9ca77173f2e7c4bb4bd18a962f3e2a48a5c979b0aac44c4a139426260a5e5c52713012f262b98980978f152c2a4880e978b0a9c4f14bc392be0aa442e4bc1855622425dfc78f03811ace35983e6977b17ec28a4bbb8c3213342a48bb99da211525dbc23b0b412ed66888d050b2634525d9c4c903812ec62f7848f0a712ebe36a84b08d0b1cac3424bad858a287a5d5c2c514552e9e155889697470aac4524ba1803206ca5cfc2a713a12e7615389d497370aac45d440f81e2103a336c47f0f061c643364b8f8602211a5b2c9b7141d2d860e6850a89cf090c2734b5d8bfa0a6a5a2cb45130d1e7e291879e969f0c643ca4b45859a201258ec0fd069910b6216840c95ef134455e4ad98bda15bc2714abd8bea1452556cab50ade2ab255cc2cd1005294e243848b15ed293e2b58573136529361e985d0949319342cd4a47891e2cca520c2a9113d130e32684c28cb30b1432c484383e61b54421478b87661e2c3cb4a3d864e28ee0d481b494730c641a749998ba6175c4cc47318ade1cc251bc3270731289e2b787c8942f10640914a158c2e09143c1879692e31f7c16489708d771aec22a4a13956e0aac44f4a118f061822507c96f05921f4a506c10d069204224dcc2a713b11976162861d0cb926de16282cd0fdd26c615389dc935f26dc4d78547136126de2a78549136d233620d8e608027))) (q (q (ReplayFast.packedGroup 6 0x4062387c70f03d207940ed8dce8e1f1c3c0e681df1bcd1c3e6ee81d31ba5138e2438ea10e421c3c271476588f6060a283c5d708e20912280c529192113fe27f8df11cda141c74244ff89fe37bc27e8df289ff140427f8e6e8e97007407a473f8e961cfc46e88ed0a3a238a3a5c74b0eca236c29188d68ecb147c29488e08e97149c296852f16f91cfe39f8b870a4a2dfa39fc5210a562e32260c47509811cee0aa8d388e6f095415f473580b2015c677472982a62e640714713807206cc0d6856303811ba6152897c8aeb024c2ba46639892311a323c2f90681143628f850c8b5b273c15389748afb03c4088453d81aa052a1dac39b07691426761802101820572249c1430c72075a227c3bf083a1e2c1f143f984ae3c1a1fbc5d50b5a16a42d38bb8874b035421f817e86bf1d2c76742ef8bc23c620dcc6e5050206e216fc5230ec90ade31d81c285630f4c20941b98e623d7c391417d888a12fa0b1c2c90489008e267856b0bca18642e982a90cc615f43618c3d02c6008c2cb876b0eda1d74226879109d6142428583f9037205f40f882df056e1ba20bec16302fa1ddc22782ef048a0ac429e42ef87f20e9425284930e6e0ade7a283a2804717942b584cf0cc61b0c61e81630afa0aa430c85d3047e074c2858753089a1d743b6879109d630a41d284a702fa191c1fb82ef089e124c39a873b004626ec16f835f05620ddc122417d856e05f429ec53d1f7115f6267856b0bca1c4c30481d30f11114e153887a83df13341ad836f03de11521bcc0451e210d9639f87a30962162c27142e38e52116215ac551115507de4528989054a278a008c58f012a14ec1cd805720323c7c00882e31eaa0d841b2857b0afa07dc1bb837908a617b415d82b50a7126860c481ca87470e8c4d04f63863a158c3ca4f61873a3c8a1e3c099078e10020fcc11703f11dbe23e876e8143028404c83e29ebb094c16282be9eb70efc1ff4f59863a21026a4c283050235227a9c47107cd3d4612781fa8e9b1d3430441ef97d6064c0f7821e9e971c6441e4e61863a1e52688c1b3036232561688eea8dcb17b4372439780de0e5a639c2d31cc12fb62a48d1097d7152464a460f88f6183a5eec2d318e520765f5881c947b2fb45ee47998aca28f2345c5490f3118fe2b0868a8b4b11ac2d241a18ac606821c9c1550c7d0e461c9863707211e867d186c90f413d0e0a98f0e9e7f00e47784f3d89621b547674f3b88ca0862260c43909813ce6168863c993b1e0c08b8c9c9bb310ec4aa4bb38a463762132c2190e360f8c3a1826506022ecc757471d8e3a1e5a79bc48709e53cd6079829e949b3ae45264f3381da0a7a5f4c0f117d2173c3514f318b82170c05a4f2d89a60c540e040ff81fe29642378a6a984f309c4be4af188c62bc2795c5cd0b7e0a72794c431110d2cfe2f28b3e9e4f12042604b5385e23ae259bc5fd0a31068626a81a103ad2be659b8af916a5315626a8b1287a317fc1e8494992923152125c24b044d3b6e0d58eda9e432f044ba4f1d835a06045ce4f1b974e25ea78cc2570e153c5e0f8820e81ff118c2328a54811f046407f808e947f186c30e8a3e9e2715642a68a609d4b18cc0a74b138ab6075a429cea5162611bc57240ff8466214c10180fe8c9f006c3274f1185e60082787c09901c93c2e1b880049e13173c0ae49998bb2266259fc949167d3b6e1698eda9e0f03c45ce82370d453bee4ea848713ad3b6e7598ec31db53be62fe8eb90ba119be2b9866e9def3adc4364407880e0422779c9791ddf0aac44a4ee398a225da76ece211bbe07fc70240af853e02bc2e84edb818a0572526c5ff14993b460eb85cd02853b360eb85cd09a613540e88ec7818a0082761c25904b6008275cc25d1d713b06076810a8c833a4c73186411d1d3ae612f80209d6f0b6c4414d9d9c2e398c15d8d9c9d6b138c2f68ab0965f28ac16d89e095f3122c5974a5394a62be23c9c79303a209640104bc99792260a756cbcd12f93a96234846b15992e8e5d189889d4717fc1e9825f0ba104ae095814c9d3303c414c4e61819a052a580c5cf053519762ec865c897f05c425f4af995f2123c5804e5b94360b6c4e84ccd9526121c54f442988521e92393c72703da07a40ed8ccc9c47029c05485d0872f11fc1cb44f999ca13e46894e07855622825e6cbcd153d37662a8865a98ab179c5a04c53978631544c34bc398a62f0a3cfc2cb0f3d36d6539841d15010db61b68ec69b630f042318c749ab31c14085414588f20c5c77f8183079a05143178371071d051623c84c7028a0dc41c844f183de13c259fc5ed167d13c61ab84f09aa7066c0cc88569a8f05c42634d11899a13a267fc64d197d26c64d8898299ef17f428b4b258c2e18645924c8587823212389c56b0e261e5a34cc4450d3131d663a824099c311141aa4cd98bde32ac27146798bde123c1e2867909c5110e2fc864b088532fe23c817100fd32ee23e81c295f7107c57d49b9937225fa4fdc46313f51dbe067876e997311845494cb58bf617443e6c4d70f99183e2ae860e982f305c0104c2b860230aa659c52d11a932b6188816c99571c942004ca5816e3292100c56b04011e1e3c3878099531064652c3010305328e2a48c9e9943109c3494bc5860230d25ddcbc513112e762ff8efa8ec3155c2a4895a840314a41004207973a) (ReplayFast.packedGroup 6 0x3f1a656c5fb1f21312601c807c835f07f47bf408f88f632b2025c1af011d0096012804a929310ac62446a1884e1a8239ac6011291015602a873480870f2c0214bb38bce2eca766c2d31d993ad642c8eb4842b175c10a40af84be02ba125c55f0495080630b820092b311b44ac4a158ba628521c9c091072525262f2894880ff11dc03f4ef180823bc20b5c08502d53f2e0e5827f1e453e8e0af8fa2939b17044e64c6988ee158463447018c9a1c02356c46b060610843564b1581aa328245bc8b70a5a2c527e4c46918be3e9a34dc43f0d353dc61ab8f7099070ef42e58c8307c112de23584b6940b122c16d85388c9319245024fc781a60c7c0bf4f9f8aa23e7a74ec4d11d3a1fc20c8c1c703213f0e2eb86769f7f0c340bd4c75819e044a3c3c7870c112ff6233811718e915ee2378bfc881b0cf42fd83cb08190ace159857a9ea70c046074bbb81723d4a366c0b908e204da22ac4550d9a3ed25cbc98513be0a9c55d4b8d97162e342b98b92971715ac2b78b8a972b2eec55f4b9197222e5c2b48b949f7b17ec2094c078a92301a7ddc50901a23baa754c4cf0ae6142a108c2cf00c211cc75482109f73156478c4ce986322102673c47b02f51a7e02c869e80bb01746738ce888b7119422d4fb584a60b141364f1d822e1cda782c0f11e0a391475c8f1c9f670f647574fad8c3a09543bb4fa989022b626a6ceeb0b72034403e48438836210a64fc41f193d350e74381db1be9305e2e6825f04ba2fae3c788408e7b17cc1e483050e791ace3e582c70fdd08362eb86b280bb01746738d43041a35320b1c61d02c526a61b883908dc315ac5f544eb83e226a215ec4eb0dc20af260ac25705de305a0c4c3390bfe0f2c2ef831f068a3ae40438c15173a06240104dbf8cea069c7c7468985921a243ce479385a2069c3c94d0b9b7e36540988d0a80e700ec039405f886a017a0e7c461090e073c22c4b7b95f22dea7d3c4210cb53e9600d801503613e8633a81bc9f3f0ec42ca4ea78aba193475344938926048a7cec2d11d8607427cdc1bd037e173431c81d09f330c0c48d4f97864a245a636c4d118d93e5612b80d103a93e4e16a81489f23135c19f85149c8b010401c810e99fb00840608d1099f3075c31c85b88d570cf43f8420985a21aaa0ffc2091a0633e40ff8cfc96cf162c2c78e449693120c5a44b2b9656122c5a64b5196a22cb45b3467b8b82173c14e445b86b219ec22d40c585a2096c06286aa870b0b3c2ac83849e73178479c49a98a8e26a23b2c3170ec93e3e2b181b49f1b14b445e4f8b83e2095416d82c705793d2620e8cb3877e0c0c23783e098b7170c3674b1199662dc240fc81f08e211b45884c4f98b6313c5884db18c36175c6d84dff8b9a16fc14d4dd781223d22104cdd71bfe08246ee4dd7841a080c6eb4ea58c623a926a4c18108451bee20f842114d10a26144867280170bb47d64007873a054c1fd800700163522003c15307f6001a198c50f0a261742075c0eb1db20e8a0abc1570df50136045804c800f001c1984f899db203a27c3c3fd06693e160b280e102111c360af85308df70e7c7fc453180b23d22211c2f70e190cce0af865e851b0a3419942e18d2e181c1708422851b0a3429844178df6105a7c1cf731efe23da7c0ca97084229ba7bfcf73058e25ba7bec9d905b6288a7bdc90312220b6c4984f79965e2afa6a2c9d705b62882286c4cb0a1933ae53c8aa108422afa673cce7041207fc6754ce799ce080c6a24f7794ee201405c89868d473ae43514f7580e608727b9c2cb058a24427b8c47f071d3dbe17487069edb17742f0818103653dae20d8a7693770fec074471180b23c8a1dac03b01bd0d861ba83b50a761c444dd8360876b0dd41da4dd381da043a6a4c503000e003c1984cc79a92374c0f68cc69a93078c0f28cd28efb35243be4f6988d211b43de4f6790ba302444d4d0f9b3639746bb8dc5005a343a7b2c47108e62b127afc3191dc923b618c88ec8d7711ac35d44b7876212da132c3bf04c93d561df841d07c53d1e18e8be09e870c745004ed788ea10e434d472f8a961d0a22bc3590a961cbc22b4c8f8b86173428a46ff8892323a299c2ed0a6505ae098816a8a6702247a340e58e061e2204ec159013a0ff429986ff1dae039233fc5610cfd0e9e31d86330c720c641cc81bf1f560e9a249c5bf0b86124a272c3bd0b6213944714ee58ac2070260ac0c301de10ac08748eb88f60c8c475863e982718642a58473048920d660a868a903f209c2348834895b11b4234881e894b187c25284ad1dc930466088c129477158c1948a3a9e3f01cc1124f19859e11b412244bd897a18dc2cd4f11816e03c47884f1786061a2a788c43502193bbe7778a849e1f0264073424384861242767c15f1e1d37ce2658756992315246484df18be2185c16d82c90ea908f63618f5f111507be11e81ee9bdf065c4454de79c4600826e7c2c71e2d1ab63568a109b1309640a14d398ac6069c4444cef8ac6075a655c47b064605ea526ca4d004131261e58c478bfe03c42094c298bde32ac7674b7d877e17bc0f9848b083632aa01ac03500e92c0678582f300091a0e1e5868280871d9c23a8425008605ea476c561037d238e23e816c91c314742b785ed1dc9235e2e08b0080af016402b8d8881070fec7a1404b8106012a3c4c1550126)) (q (ReplayFast.packedGroup 6 0x40c6e483451b7a03e46a083fb1b8a08ac11c8dad1fae37342cf8f24805f108c3c782710365003e1fd80ea800308dc05e81031b9a399c0008e79001e03e46bf400f82aa0a0c0078e6906923a347498093095e2e644dd400f9392098462484db00720ba408280cd1d2601c44dd8d150d1e1a54797808504f20a2c35482ad111e108401783088003399c0aa8c4909b60d141a38e8d1cd23a4c0498231095e386c0b780590d521a9437b80f91afe0a0c3948001001e0fc4183839b06e63b8474240bd9cce041c6e681551392098462484db1a6a04cc1a283471d1a39a47498093006212bc1ee816f0d520fcc37b80bd001e0c22099ce79139208c470d8d35020e373462481331a2a00d410d8b4f13fd04ce02c808502661ebc1ce8e8c820f27241308c4901fa040c6bf81071a6a0a0c0af8e930132168c118868f1c3619a402c80bd1cd20c641a28f4f1d1a39e468a80891ec11abe775863903811a7e0f187b287d30fa4764468988de10745d9438d871a292a343caff16ee2d1c20d8b2682b738ec1fe8e2a82b3056c0ac815302be36020adc68702a2056c69e46878e7634da33bcdc7102a11b457044e9935a123c4cf437f86fe0dd4274465d9af612bc6bb46418c82344c255894d106e018457244a98952371432cc4a7095519161428d648c3b00dc6f344a9895212aa29bceeb05c914d6565847108de205a271ce890b1a38e210dceeb0df2086c7a644e190ee21fc210887089132e345c844858ac636740d0878e88bb170c2e68516872b0e54802838e88b31164574855912a511662ab8555127911563b089530a9a2e1221bc5570aaa24721f6c6330c723b2a1daccab0b9618fa0e7c43f0ec905e620c810c808704dc021863302f2013c54f417982f218cc09b83b482f304dc7be817914ee18ec7a181371efa2aa40bc8a77039e155429a41cf9efa04dc0bc8a770c76073c5588ca1016e0fb429088a287db073c09b8ab1099628ac21b845507af066445141798c6605e420c86af07ae10dc09b804305aa0b445158805022e0fb432e8c610e660f0c366816512bd0fb609b8a2b086e0b54402811707ae0b447bb86451eba010c5978cea82f310dc09b804305aa0b440fe81791efa28ac08b880482f33044319804f07820f5c2ec82c3145620147bb86450ebe138c32c87170e3e1c841e183ed08b211743668fb5090a122429b816702f21a7a21bcf7d086d12e62ea8c90886f0b4409b8986839f04dc1688f7d039e261a15fc6dd0e560afc2da84b8839f010c09b82d51efa30340e782d10c720b0c2ec8a2b15262a7c30e8117086e3ddc53b83c10cba318439683b705d61c6c7da83e50326222413a84e1155119766668abe8c8b1b7c371871b06f60edc3af86cd09523182271c3c1022e18746d8867709521a2221bc1371efa28ac0e78a93022e010c54f82d5181a18e455f84e3086e2ada271ca2b0c3a1764161865d04ea09041db84e30c8a14ec55b45358afe299221bc5490a962aa453284d11845073e16a8137086e20120c5cfd10f0504de30082d10c7618b409b818b18a504de34381370556224c3ec813705560b5429a81cf0c020b4437a871f07861e740b28c5312bf10d4078810d16a6029c783479d85aa1e743dc47d9974e04da3acc54b04191a1e02182d10c023ab229ac759026f0b444b78c5100860b4416a87d9039e18ec31682c3086a25f44bd81170a6a062c4bb86f50e2e1c7c39083c318c204dc24081650d0e0f4c5a9453598a20b444bd8117008625f430e82d50fb218040e785d30586257c2f58255172a2f4c1e084210dea19dc38b872103f6117429a8982972b18041688c5112f6045c30e804305aa1f642e9863b058615fc7a1897512fe155413b83ef1f9e2e5237ac4210ebd062e1e58ca114023dfc18686f501a63ae40c58b9c98a30b4416a87d2839f010c16a82d118a23f8478881cf0fa53c463008ead08423b8a0e7c1cf02ca3c447ee41cf9fc20b440218c511fbe25f44bd8977022e0f040e789889fbb0b446288fdd12bd314616a8c5101720aac3dc4c5198a23f8631d80b719413f7e16a863b05a202dc3f7896f0172328450d4fdd85a209fc5e14fdb8ffa10843fb429985322ede1168bb69b3b36740e04fd78bfe3f5a5a9c0f1021a15f401b80de8deb25245a986f49fab278c15488a49b3b19d40d481be8e6f06845df43b5809e2a4a171c471022e0f04171873685e31cfc6ce404388623f5402183b501e217fc08782f11faf104c4e3c67b046e2732178c33901e2014c31a404381e210c40218fd312920bc431aceb91fad0ed616a82d10c6a08b41198237173a097c1da89c7043918d607882d505a218d43168f2b1d323a8c11883b5138e08ac10e4807900e1fba7eac2d10c6610c43578c52900f3f544034fd78bfe23d43514fd585b61f8a7e9c3cb0d953f4638c875e9f9f25bc27a895e9b8f11ac23988328fb711a43ed4da99f9e36a42c68dc69f9f164c2c58dae9f9b175c2ec89769f8f173412f8bbe9f2303bc4434f878b5a29923acc2ab110509b63ac826c9efb18cc0274ab99efa2aaa4b8cab912e113ce16d84f296d32be45b440d38186034c010416b82a205aa2bdc5550af51b3616686cc9d5317b4754405f8bf6017a1d4c3a91f0d001e049800697e717bc5f94dcf8a9a373a286c5e70a1923862a788e0828b10e40a24f7f887e) (ReplayFast.packedGroup 6 0xc643c780850a2a025c1458033000e04fc2c5800b02063cc409e805900b6355c7108dfd1a02057c14180890e21016e0a080951c9e016c72a41419ade35a402dc2ed03d20a3202cc05900b6383a04ac15f012a1e8209fc0331cca35f470c8e771d06390c0af80591e82025432f4007868a0214276851515ee0c7418c84ef0b3e2c041a48fbd09f6001c04086150942167c09f8607157504fe01985930b1638dc3218bb51c5e016c2994081817e3cc425084bf0d0e36a409f81410101001e1a28af7063a167c1a48fbd02ca001c072c2970d0d00ce1ce83a1073639ba005c00b1b9637046d98dab1b7634fc1d0805b1e820254199400b80660e840058d6f1ac203946b4400b8742024c0a9800b1cd638240ce853b0565002e0a9809302ae3954702800b0a61055e0ab80e51c1d055e0a9809300b214c40ab87891e8a0ae47a083b91fb23a02019c0931cca386473b8e8302aa016401942e19b52164c2c580071c850a2e111828f01820a2a147c0111e61001e2c9858b1aba001c717422380120d241a28181007206dc070823701f205a4111822b13fe08e42cf8c8f051e0a4214bc4a109890a460c0807d03660b440ae428f89da0c745de85150bc60a4414b8a2b13c22aec55b8abf04aa2cbc3618429051d0a5e29782938552277a148c8a310da2284449889f112a229420e8eb70ad63992111cd1101da1e3a0b4c1dd0dfe27fa099c0911cb1041e0f488a2812307a430388a2805f05940ac8e591ae6365c04c812f045638e404881690d4e195c08d82311c25004600481070022345c1a28d29069234b41fd813317ea00e47b68181005e08ac11b8e9f1a4208e46928fbd0b3e34c42c6828313f100be68884ed005d04ce4ff8237047209fc6928d3102be13f41d58faf01d1041e0c080090072041c0d9831909de04cc0088349068a043409e828b04fe1bfc148822b046208e4111859f010a0b540b984a3052a0a5c7448e13052639ea14bc16b07f60b8478742959a9e35e46b682938a76284a0b5c16b1ce50a4611c894685170d244ff81dd18a5041e0998345030200e416881a71a22041a10dce391c7e05ae3038488826731244e48039061e3b0c367812681cf21b444182db1149020e6aa8e391c5638fc04183fb01cd02f6055858d1af23a2473983fb017902ae5538abb0a5a2282051cd5f1c3e393472f8e031cb2054c04883ab00b20fec28140579ace353c6aa8d5f1af21c1c02c815507563d146eb4011868a060401c80aa80130d140c080390022015c0518d770012366c055c0ab0f1e01f40d982d11dd6041e0ae89ff013708e4647400981fa371411b8e5d02aa34bc097809b00121a940b48091045638f204dc12f0136046c1188e14814708e411580a300ae00441a480391eda06042cf8107046208dc5808d110dfe13b418e878f1d4603b46bd8d711ab635fc6a8853b0b1e2e4c5a1841d1641041e11580a3068a0d240088057007208c411b89ff1d3e323c0ee81070c7218cc31d8c530d9e0b44624800100e20e542768bbd026603f46ad8d511aca33b41018f7a8267070c2cf84c7093a19043438e9716ce19645bd4107869207741a28c8f02ba314a072c05b01ca3d02051c18100720bcc118808500fa06cc168836b07160e24111408585e60c641b5405780220d241a280e1014608c4115823713fe3a7c11c8fbd00ae39c46958e791c5a382c7288099074202540af82830e21015e2cf84fb020e0e74042813307f60cd47a2816b1a3a348c02b8d2682d73c3c7678e671c4a163c0ee8b470552230a099cd330b46398a042c39d0d2e3cbc381808507f60cd2083cd2f1d0e397474683fb1d9e039e1d58fae814700441a483450072060413f80a31a5e3a1c73883fb1e1e344434b830f06321c0c1d1836b1cf9028e13f801106920d140c08039045608c411b82391a220c3c18c878f06d6025c0518e791c5a382c72883a1012a02ce0af87108147028c07380e307f6057c73140a3873a1a5c7978703010a0fec1d18e111c6a015c72b40859c82385c7318057812a1c32017c30f0f1e02cc77c4011830200e408180a301c20044052802f018202fc0d9823706321854687402f8022029404b801d010a028c0a9821b04fe0d241a281810072038c79786a9005e39d46c984af0aea05ac0968d091e9a01cc20a8319036500be04b815304fe038c34b87030126029412f803903020e7401784fb066a0fec65880a8805f08c402b8fca802306041bc8011046e0012008c18100723db4017821b00721bfc0c08379010a028c0a980e104fe040c1a483450bfa0a5411582310472167c3c7802100fa06cc173830b03fa033430a86c51a1e01540998011020e0e7400382f10725004664d8e791c1639b40088d92826704cc71640a3814603e41158d5a815302a406087090365028e10d828b014608dc6b240a380723db414980a305220a5c6448d48851703e41a28d6b1aee02140aa809106920e7411880f91aa2197402c8f02843702141a48345046208ac11b89ff01f23a7c11c805f043635fc6bb8d650cba356c6a883a10126163c0aa80591f89086e2cf828b1cf239c4716821b1ca10a2e2cf8107026602f41fd8e931d0e086e141858f13bd04ce71e80071c81041e72e80071cc502160818349068a36f46e480f91a820fec042823713fe3a7c6db805f017b0a0c4e940858692))))) (q (q (q (ReplayFast.packedGroup 6 0x96c1994347884a3f4a19ac64d08ee131a199c47902e218944648ea7006a101c2614309825e13d20f7c56b03dd0b9e23b82e6860f11e40b882ff82923c3408642f38baa1d5a178c2d30ca90bbe06a869085db0df41ba83811979089616a822485d311f421d8d4685cf159479c42e38326321a170c19311150ae606686f082b711bc181815b0b5216ac3ba891a856715ec508428f872a0a3c038429588ee1574263836d028e0e54147c01906e108962b2806f044907be332854f03de165a146c2d102850a2e0c981d484f31dcc7cf42718c363ac2137c0d71d8d09b60e38cf6826b04d432d4247834e158c76842278e4207e2111c0651ee9086e16482e2833b05ac0e841758592141a0b5c5cf12a905a62e7816c82c3186c79d415f85aa01bc2b2822682b71554356415981b60b4c78488e282af0a0c1408d4a82a719146f641418a923262092c5470ad2165204dc5cd0b86026c28c411b8ac20c8c23d88ee820b0c7421e86510c5e18c435e40b38bf23bf2052c47d030502561bf8594812316fc2e0843d0d0102266168ba280ab268c27489a4805f11d41ea402d942a2e8a007c3eb1b9d00265dd80b904d9001e0b083fd1f120ea2000c00f020a040c04880e1000e06040b4802f045627fc11b82391e561c4c06a80cd04e23c1c0598297093e00047a681a70e7e025425584a90d0e00247454001801e00bc4ff809101c2060400382371e561c4c06080cd024a09c478381050696191c0818297093e08e411880b300720084173822b02d2000402a802d03d2228c3038e831d223f946cf4055814a122410d86070742162c7198dfd1c5202241b040018122003c081810502d200bc0c0822b046e08e400389ff01c23cac38980d5019a09c478380c1024a02cc118834b0c8e0a5c02a811b0722127c0008d0f0c821a1c5b384a70129046e070815903fa069c39f81411a1e12241238e4102363f6a016ce271b1e36bc0168d048283399c6e68da1005a345209fc5e90bca2a1a09ec52b114500be01c800f0302001c01780c1020a008419d834a823736b468181311b190416082800e816b17fc20988870b8e173c05a400f801e27fc01c81811a2208dc04880e1000e046a099c68f04f20c1a004c59f16ce391c0048e9481eb2a1455f848f152503ae2ea85d7162d0226044809319e1020e0418824817b10e423a8182816b0f4452640ad93a62a141548894801f001c0c08039005e003c11c80ea8123001c0c08039012203e405a802f001e02b412b826f0a1208e465680f4816b03e40c0803913fe03b46888675017902460038181016602d411589ff046208dc11c86ff0266041479587131dea1b1409e8d7d1afe02446ae413d827a35946a88d3b05762894514856f145904f624480a50c0e355a099c0b513fe060411b80070072046c68840a58b1a2abc0528aba82373cac05ec6af0e2502d60038181007200bc05e80b50206003c075cc8f01cb0cec76140b5800e02d41a58181046e00e405a8f6d0a26143c19d8f0b0c3a043205ec0b5000e14441a540b58302001c0178039068e041404d800e816708e4115859e8147034c0bf409984ae0a7204bc3c514d5025654e8a9911322a7c54d8aa10a8e008a042ca7d083a29b2040c5e9193d016e2338a6a80b30b244df81751105015e4ec8aa90552226a019c7b90fc60aa4402402f807206cc268871280230bfc177400f8522057431c87948017159475f40098b2602aa003c00906920d1401c8f6d0302088c003822b13fe08c411b82390b3e09fc37f873f16020214276830f09de0c6418e878f1d463ae404b800b02060a741478f31006604f4007858b0b262ed47008d5d1c4e0224059400f8066025c2cf873f09b6003c02c8011005e057c04a8f2301123402017c0331cca388472784fd00b500466be8d691aae13f40a0400f82ca167c040812680170604004800713fe1bfc11c822b0b3e1cfc3c78097007213b47b6823716023a8c118831d0632021413f822306920d1405181590016004400780e51b8600bc696400f9b52138c04c80b505da003c02b40b59cfe163471840999c561634739401182b2025c751827f018202fc14a8615052e038c24f868f0cae0044271816b07f603ac685809880232a0c008815a80172c0475186ff0b3e0d241a282e1052e2aec343800b014b149c45040a3814a043204ccd951ca6046c7064083935611cc564401183d22282003c0070132088c2fe8039068a00441878eb90105027620e84211179026601c8345000e00442fe8223030206cc6888271010708ec14e40118bfa06044a3851500fa06cc26b82d11f75001e1a28039030208e400383790f9a2af400840078072001c03e8181027d00461a281810472323c0038157046208dc01c807d0366088c1a48e9f1f7a08ac27d800902a6004401082e70105004611180c1002202d2041c22b046e060401c81b3046208e42cf822300120d241a28083019a049414b849f015636a402b80991c7638c46c5809d1c55026605e8132810708ac11b82390b3e08c4111800906920d140558da900ae020c690858d1a61020e0418099017a028a0a9c0390b3e0d141a48e9f1f7a13ec09f8021061a054a0abc03902060a420a9c2e101ca002a09fc03903660b4400e8508800f0d14111834903023a7c7de8239046e08ac11884fb001200e47b684db09da) (q (ReplayFast.packedGroup 6 0x181c08e46438f2a0c3c0228eb909a2197c0d644c7911218dc3178be10c86131a340c8a708e61ef233dc46f0f7519a61c088890c5213445f085dd18da0c3c77c8eb90cbe1e3c07689c68cbf17f40e3826d0cbb08ec14d465781f22732001c009000609fc32b465990ca148c4334361837a06fc2e583608caf0024001865589862282301c1bd1f36167e26984d501b915162b187368987148c44e44bd8352167c0e043b98456087a13fc52f0a4e2aba001c38100060c741fe843f06a90426163884e800700241c08655013a180c2fe8003068a07243f8409d95fe14bc003c09d0985000e1c0860306420c3c75c8003000d01561c58eb2800f17f4268851704762d72001c3810c060c8418784d10bfa17740e3802101da02ec1c0860306420c3c0e386550936008407684fb04fe0d0c00180551a7217f41c084d10bba180c190830f0042388c77c8b4f127e03b432a8601141a001c33d40558702180c190830f038e015408481ac80ab0e043018321061e00842ee84d104fe195424d84fb01da000c77c83bd128e159c5a7893f0602075c67c8545151e12f424d82ab00aa0ee225ec5d3059609143a187a3097a22ea301c38107fa0d5420c860287fb13440de85fd00a600043f88517067608ec1fe4603870213440de81c10ac619545a785fd04fe0d3c19d81c90a2e08bc08487270596180a32ac5fd067a3a72321c3431d39180e301865682133acc77a80ed0182042230ec64d0bc7156c76540098702156c00485c78c9a3b2a2d4c0dd0f25162e0698dd888070054194858b1e5a17740e085cb0b8a16fc201459d818e238a004c3810012156c77a859d0356068c2cf88410f1e03b4060861c8b3b075c7ca859e8b1f1e3c33a81c0801300241c08c3b00120e0413f86010b1e16742d486430caa121405f80ed0352171c2f18ee31d5a3bcc2cf8089077e21041808a0d07c2059477646558b8e1cd432a86578c022e8c7718ead14263bcc07188fd0a962f022f1c5e30a2a11a42358527114d19561658f731795178e2f183c708de149c56e464581e63ec2004c3810ab600242c6c31d087e1632004c59d0012190c2e3c6450b8e107c2f146458842107459985271179190e1c08641982e3c1a2d4c3810ab606fc0eb83210b3d002600483810b1e167460b8f07060209fc2d4461d82e628322d4c735101a18045d18ee31e423ab45098ef30a96038c41e848b136e1c5c5e48ea11d6900261c08009090a03b42ad8587038100261c08c171e0e16a418083210b3e002458945e39616149c45945c795fa149c458400983260e042c78a3d151e3b8c406860100123c843978a128b5316741c0855b182e3c1c2ee81c11836172c2e285bf09a6193c6458f3f069d00261e083bf133a16d41e083bf001220aa2d1c527055626d22cfc58701da19d22cec38109a2164a2cac0bf1d81164e2fe85810392145a2c8c34500021fc2042c6fb01090476076829f000202ee0908e23021d001e16c8165174618042f28ead185a1b5a001c0bb023a001c001458f99d2134c2df85c50b960c6447685dd0b1e0d54000838b1e7d163e67488ed0b0e10d467484d509a62d3c18c80ed020200841c8ca39007a191c1c8410982e604222c6cf2d0382172c26a80a28b0f17342c3458b837e075c19486748b0f16fc7d84575846e0a7208dcf2d0646046c0e084d501a500fe01f803506a914ce23788108a63152c1ac8be286a300041a8451f924e0b1c511451588d211ac5624513859a02e47e1450f877e122c2348c290da2143c36b45118da22df4421850f816e3e121c0c3810a0712a45518527113513f635982c9059e2442276c01f003206c2254c51f0a5a2272253c4a711be149c5c044a78a3e14b447243b983ca07b466542cb87720b2c162884c880f3cac28a43c788d211bc45443b990b60b1c424438187020ee41e38581087e17f40e4822d0a2e101c21243c7870216041e343d58f7e14b441743c7877207242fe851708ba172c1518f7f01da1f321dcc3b9075212821dcc1c907020ee42c085fd0a2e19f426c84d71f750ee60e483b882ab3d2c3d140e38c2e11a424585d3048209d429c87791d420f241d9815517e63d541df883d078e0ffc20080e31db23dba198c33b07aa0cc21dcc381095218045d183a90c023ab477183b9094d13a645d852d163112ae25584c30a5a138e57d8b08898722c420f88b2897b294c42c44ab966210742108f8c895319342228581097900ee3e682d1034a074401d824a894f22542968a7e885322942968aaa87372174296897e81bb03741cd431188f60c940e1817b0622034a192c47b079a3a6c06983250305109626c85cb09ae034c0e144139826058440d440f8c9a157476544078c6e18c42ce44039de205b21feceb905350fee23887da87e70cf424e840e87030e0429480aa87a305c463a40ab8c0202aa1dcc3bf0916107c2fe83b90b9a37fc14f82d901c22df21dcc5e50bfa2cdc28b832d0ace0ffc3928858816b03cc05a43a981e2017c19e85cb03922cda1d1c55904210e6e064802087270cb407084028717097c79943898aa205821c0c381154d0d9624585d306c90e06297889a86fb154435d436586ca0df4122437f954a1b0c555437d8b22161c61b4375895a11c4417437185a2095c64a841502850d8631b817a857f0b2416d8f37090e045c15f87a28667) (ReplayFast.packedGroup 6 0xec37c44d5940e11b43f642b58a8e0ad2256c2a710f112ae255882508da2c3a255c46908e220ca09bc33d09a217ec11c8bbc80d700ec0018601172e14a44dc403b80d600ec09b86a489530c7460d403b80d600ec35282d10952067c0d28e9b0a120c341d244a98e66050a1a9c31f0082060a137ce9b087e070c21f8fbf01a500ee01d86a5026e01aa01dc06b0d4a00ec1a981a5033e1b3c13784298676026a1a9c06b05aa050c04d824b067601a476141f386a60d5419d832a826f1c34281403b800601ac01d8bc300bf1214168805e80e32a1c20e8a78807701ac2af85c7007610a403880030c02015c296889880e31d5c2558003188601c400186010ba600cc02b80ad00b2122c0f985390f46137c2a48719107a22da01dc6a500d604dc01d848500bf069c2da80c103a100ee03586a50a060cf404d8e9f00be03bc2c0803b1779129e39b886a88071ab44f842119662138a038c4ad0a5a3da2035c4a719fe129c254840309aa01ac42980710e3e0842201c55b08fa3d6418e84030b96167433a44d5894e33fc25484a70ab613542da8bdd1d9a068c2c7801d1db51c7e2da86ce8e272cac2438a468b6b173412c825b17d513567c1806b151e000c038893f0ba616d44d882070a6216b2035c4a9094e23b40358ce90b9a13540d6c6cf0359129e253864d09521adc2ad822f14911c467b288208dc71b8c3ff44a7894e12a47ac831d0b96000c1d28bc28d671acc3e782c912311ace16782c70fe512a600180710c0212a2337c619164a10845ba4655963e10845b9460f8d7a1ee22dac9db054e2602254c4a900ad168e3da82cf1091129e27e8003094e16d44068fd500e2168a2dac6551eae23b22d1c0030b6a168c29389da8b47174c44e8ef710fa1ce442544a780e2129c40e873a84232a3c00185d30c1e1acc10885a310f621f4435866f1095168e00185270556259a108c0030b462202038c21100e21a9435dc0db05a60564071c15d063e0c347614071842233fc0718b4f00e1038e303821119fe038a038c93f00e113a65e98469184d038e03884e90422187c31186a50d761794001860100ae02b42da852d0e26038c43b46bb867a026c36744e9962211a42744071842233fc038460d85a618340a580d71d8509be169826e80e3084435282d300e2303c4c7830f1db501c6001875700e109be761826f02b91ae64df82c712051ace7b981af11e501c603885b59faa0aa439b8893113e22643bf884e80e32a3c00185d30e221c7c03887130eea063c16382190b6a093c3038c708c1f0a9c15486b310c1166e2cd882908de20622cdc47108e62b321eac7e308e2274219fc6b913de11b43f342118422117c352833f184a166c3978adb0a5a0f54236846b0f750f5656d852d07aa11cc454459b8aba183a19fc2110006166c5a7833e8b37084400186010066015c238852d11250cfe34082a90cf50846001860100663f5410886bd059e31fa108c5d30ec230945a78c0f0602181c352898f0006180419f80ad0c2e1de43d180331886064c2cd8567092e1aec0f482108ef31c64122883d1265084630b85d31dee3dec1548f130422273a2cdc6a50ec2263c607830f0642068c2ad859b0c6614223b9c773123d1dd63ba89090a92242a3bac54d0aae28223b9ca1b1f1629ca3b2cc0717f62a923abc75708511cbe06a872e8eaf000c3ab8ef68ec31cec21447578a5a2ae239dc73b0e6e01c239dc0030c02174c02b852d1dee1cec12a889f031e213a39dc52d000621b239bc2a911051cce0a5825901360cec06e4071800621ac29689c480330064038472f8cc21d9c25042eb81720b3410c851305d62fda355c55d08f6183e18b860f07323d3476f834e8d031a044f284730fcd1a06238846f0fc919ee34084710cf517ee2fd86aa8e53297423987fe86eb12b41ba8b088e4b22ac23987c28d9b1b347b488b28e3f000c484852d10951c4e00189f10a5a21c2388c003141214b443e470d85a2091a0b6c19302d91c1e232846b16990f3e1e78eb28e0709540f8811705811bee531847310051be63008b968def034c65046f588e6119c4f346f1856e0572371c2cf124d1b7e30080568ba324b41638a2887a711c42378814867f263c0d18c0f008a13442ee85fb067e0b9458085d107a6108a36bc5af07c11b3623884690f7d1af6167884e8d773bdc24b420d8e8608341df80b912c51ae623887ea8d67260c424886910b61dfc43143338bc21b3c16980cd0b920cca357c2a712fd1ab623189fc8d4f1f3428b46a580062f0a19fc09b067e3b0a2c6c55b0b191a5e18e816c8d2b00d40a7468f86263b921dcc23107711a1e01e8041029d19a63dc8883022e225a1fdc3fb0fae11b44ca46599366196232fc5cd1f611956674831909a626a21b2c46d06c905b60de81bf0b96134c26a863701a605b2321ccf9018219d22c5c41d1505145655a854b14c50e0628a8add08de2c2a13fc27f161e11ac564427f88d231aa004ce9b0b15000e0048003023b09fc32a4003870213442fe811d04ae33e40d181ab000618a431c87090a120bec74e4003823a0e042688cf90356068c2fe8003038211142c785910182374a08ec11d0a5e00244c282ab02390ff636186b9092d047600486550cd20e0408e84ef07fa3384001411d8cd2000c22283810f2a0c3c0228eb909a217f42ee86430e6e))) (q (q (ReplayFast.packedGroup 6 0xf9e323834c879f29d40f78a78812f321404b4243978605042f5803b0c02174c21d847501aa070c0c183bd0b9e0c040ae82d10eca1cdc12a824300ad0c8e30c84cd092230ac0fd42438c32133412142f18e320b440d386b50286052c180825b04b202dc068802107ce0c4c3fb89c3182629520bfc3230b3e023c1e78916828302945e185eb055205040558085007618243c1870d05e102ae06a843f063a05fc3d883cf0155050601d84d9010a207430080ad007618243c087830c32174c0a08765048a0b0c29786e28283186430085d305a2015c0a0889289b3035421f81cf09b21e0c74b860889b31d24395867f0d16222c180819301550e5e30c824518262f3a174c4cd0c321d243bb868b077a1e32052c0a502e211e45e180cd05a60524382844502190b861e68eb309b108260b88296833b18cc1744109817a04240cf819c814b0aa444c82a9014a021430c85eb0076180430487830e921c6410486a505c2224c2c5854d18a6031442742e18c3217ac30082e10b16152402b42e197a629bc16982e1029508262f580a5010a00ec30487830e320aa430c8601112608242bd80ad0dce02dc1cb457b8c4200ec2784397818a314a104c5eb014a021401d86090f061d743a482090dbe222c1cb819318e63e0a104c5eb014a021401d86090f0608242bd8a7e8413029415488930c460b0c2f58085007618243c187190f020a9c30c85d30dbe050434340c5834e031410485cd04b21e3c7c746a5816e033415389770dce25e22bdca570af629a2052ce9701491a7e5088c3506021d24395868b0d3d029606785eb007618243c1872b087e029418088350d3f323461d867f94ba2a5c53f877115150ca60d383288c23094433f415991b2153c47340db82b2036a2d1cec3028513c644c8893109e220c163858a82bf057c114822482b3056418a84f082eb1ee4441817511250bc630c85d30f7222642d1884e818f0364063867481b70bc406d8159008a1842347cc091ece065c47b468792f225d47a489768d0b2b1c2358b0c823b04744c0467f84aa25ba336c6e30eca141c3ff437795121c0c51041258f220ddc09243978a920e5a32cc54b13d918fe12781428c1b186434082450c0f15342a58904872f328c266883503260c041cb460385a61fba2e8c523056916a6062848482c31bd43f281610fd1168e2a68f188b3f18fc2cf88ea8653158c79681a1037e0ca42d445018baa140206ec5cf01b90cce77a833287a310ec1e8415b8842056a011c547004513661e6867e84db136413643e985ea0fa2014c0290d3d0f36269868e81d7174c075408f879a023a2cec4690cd9163e2108fc8836733f40d9435f8c2e0d7a1c2c4730709162e2348fa68a4f178460a45018a92140222bc46508ad008e293802289e33b6c3064397844a13c41cb458181b6243a297c141098514a63f182cf1205148e49082cf0ff1050626681408a2726fc16487e289c3270450e44df953629cc3738a8082830efc7a881408987247c16787f6895b24ac1678800895712ac15989c28957286416487f48237174c12086db0235114e72d8a78878f162c53a437f85c231ca166c7ed08ce27f206ec25901ba3e5c76142c588d227ea15aca690a0e1fe204bc09714d1091e55c837e82130c7c18680dd1d363762055c1830c76052a035c3cd01b900ee055806b0586000c3008247007601ac2e8806b0a5e0422123c24718a504260848882823b0b1451240d7819e11f47c9409d94460b243ff406b8156035c04e811d187601aa08ec09d023a0c745f082b503463a6c1d2409d813a1a92150c3c7116611ac453409d823a0ad407280d70d9e027208ec2a10a5e130a06bc6a501ae032618e8ed70d1a180c06483cd1d65035e01d82cd023a0b4c23c8171019a189406b8b4f1a7201d2166c03b059a047210fc62f0c66087a214c0d50ecd035e190868701ae3e6a206c3c5091e2ff21cdc42708190b36352803b0ba602ac69c8b4f127204dc150852f040e19ec10c860705990276055813700761a94055809d054214bc5a78d39127212ac2e982cd040e0862166c8930e360ad40018601015a0efc41e83010f2a2f8431c81a318e210a428442b5835631b2150c03b00060a4e14988a08157000c30080ab0a52015a055c03b01550396072809a841b093c75742078c361864465411b8ee629e2035c03b09be14bc106806b0542046c32c8f630b45046e035803b0cb2137c03589830a8e186410682a1023626342e98275075a14bc7b1886310be1ed4103884885430e6c035c4df0a5e148c001845300d608347308637169e137c297800318ba3d0c29780030c0e0a9c437887310fa1a1443a420d841a137c297885c841b083416684df0a5e000c15387b6841b00ec08e820d169e12b2106c03b023a12b425584df0a5e148c00182a7056a18042e9887710de21f43db84e110e20ec430c82a1041a144c24083bd086a2f9a256c00309be14bc29484ac8237158408d453388ce2b02255c03b101a14cc2558b4f0a520dd2103c983000625641ac82068a6712ac291853308d211c44184533961611b4410452d8e223d9429945038a061f5c23787d48a0711c4239898a87a70f4c411846f10250f4e2388473158d020e1e9808289c702e47aa42eb884210744cf420d8ba609d41d9820d01720bac1808f5503262f844fb44df8006) (ReplayFast.packedGroup 6 0x7bc105416981aa321c25c8193060214f40ea863b02d1082e30c85d3035a08d41b789cf13b2240c4df875b13a907be168853d05c6015a0e8c9d7139e27640ad89d0831f006401d89cf031e27620d6c5490a9627aa0c7c9d702b6274477489d31886107c34f417f81aa05fa08dc68508de11a456f40e381aa073a062c4910b620f9200cc0191481029620e82b280b31574071401980b2029430085d317860a3c08d80190552224c42780330e6e11c412a818f05b63f5200cc0191786016423f80cd05a603140b8814f82923c5463440c5823601645e18019029e031464081d0818b068c0d585b50359006608d80a500b22f0c14786190bd6082c0f780190552224c0628aa70cda1e8c12340c588ee006427e87650076083431c80c4841b081426686190ba6321c32d8193065208340a1401988ee10c42f0855d0c9a0a54172863d06da0064785420b9786029406682d303de10c418341ef9786016408d876503a3029414782e88237029402c8bc30086046c0bac1a7023a03440608dbf0626168a08ec1a70aca074408e85cd183104760d381d11f3a17343cc411b8076029402c8bc3023a1594021828f0ba605d4193811b03de2a9c3ff8aab0a8e11c42b58df1144507be01d8bc3014a016414780430aca05d408e8327023607bc102c4710a5d07be5e18059014a010c01d811d0aca05d419385eb051e046c19a84cd0c32174c105832903de08141ad8332866b0aa412a84a68667133423b856500861864445868b03260c040a1838f0b9e093c2e183571dbe182c240842c83df133430c81ef143e0954102432987820f645488a1f0ff60b24280420b8a92082a08dc5eb14ea046c53c87a71cb61b0a193c4310086178419a864d1d4e16ec17285bd000a2c0476f8b1d082d082e2e986090f060c9c10541ef952207bc54a43278f060f0419341758076029402c8bc3023a0a3c2f582a900761804449832902ea015a194c421113105d62a486190c1205d43c143278ff6058c50f428f88f62c5208ec11d034e053a08ec60105723ba42f582a900ae31cc44c889303261084651411b879e29ba071c477018b0a3c1b64059814a038c5e1811d00b2042c08d89390c32031405280e31786016427e810b886205c423c80cd05a618940a480351e1a042a08ec0a501c601645e18333064e10a45ed86190c02174c154811d112e3f54019884f11220d6429883851ea6227208ec0591862174c19380e3014a2f0c214833317b6186410c840b00760aa4300811c864f038c5e18059066613f2178c54b0825046e2148bda80b32f0c3868058818b174c13b82a91faa0fbc253866909e901665e180590236038c30c803b0c02174c5e880c517b60864154840b023b015c4498f171121031667f811c80b301645e180cd018a038c5e18cff007604762f586011faa0aa4149805718e63adc0c9823c8237046c07180a5068e0c04774842900760c7408e42a788e611943fd411d854e16b435787d308e612e208dc0e3014a3ba4214837e81c70c9c08e80e3065230c41788c0b09fa1864210811a81c70ca461882f11816029408e84fd01c61ff449286190ba609dc1f7837681c730c420c86190076174c1538277046a0f0c1ae838301aa2c5434e863b01c50e0e61887d312ea23dc030838306020c7425c897e8707106434e80b712f604e41ac84af07050ba601d86190bd60ba2194c39717860bc40528043023a18642f5803b0ba6302c19482a90e1a3e042a484cd0972321c10c81930286093c22883d911250ca620c803b0c020354194869d060212e402b439785e20166300805900650dfe1538a0e85e304741788421064f0aa444c42f1814a3ba426c411d8c3217ac01d811d18620bc460584fd0cb50bc608e8c31014a18642f5803b1dd20ba615484f084b3196c1938ac2823b09645e18329023a302c2f5803b0ba618241788782823b09642d480a51dd218642f5803b0c0218243c1811d173e0ba4193c5d3048a162c2378a5a85d3152c7c3411d8bd600ec304878104b2029430c85d305d2184419383c103f6133c09b811c864f2eb44bd42e99dd22e7a12cc6190bd600ec5e182590eca0ba454b8a5d08d6147c32d42e98bd600ec1938c0b09fa0ba2193c5eb064d09662f5803b06fe302c174837f014a2f0c01d809d0bd618243c18ca3032612ac215825886ff2f0c2f586df064f00ec30487830e920dfa023c053008d0ba630c85d30c12196c3c18397178d0ae60b882b884b30b442e980d50c7e0ba20a7c56105a6050c2e6825b04b206d418983270041042623a843b01aa05c4169814f0292042401a8d5885d7035404780dd0d9d090e2b08445169e0c646348ebf0c8e3d341a6414185d6264c20f8994814b18642f5803b0c02174c052814104860f7c5e180c90552228405680331126151c238841d0c12196c3c182f10d7914be23187fa87bf050430e824387be090c5378a7f014a10742f5803b0c1214bc3c144d98552224a15ac5490c32082c1df84e105690f7e1548243178602942f5803b0c02167c301857b099a152430c85d30e921744248888b09fa13641ef82448c070aa412188928b3f18042e982d1012e224c105857b8f06182420e80ac8417133430c87490eee222c127820a8a5f1b743ff8a8b1572027478e8a2289b31c640c985eb0ba60efc7aa8fad0eee11c412786030285)) (q (ReplayFast.packedGroup 6 0xf4e3e3846711a1020e296859b0cf6020c01183d289e322ec0cb894288cb119445144e983560f9a0d6c5e90f0d05660d6815889c31a4426ccf950c8508862768ec9044113560228c32896f18cc0ae42218bc20882257c6390b4112ae255852515ea01844ae44ab95de01844ab44a78f8a22bc030885688cb119455d435995d22d5c1ac8b8489230304068802088ff299455b8359152511ae474852b1725119611f892e885b0c041d24417827a2aea209c88d14a214ac521440d881a20b42328816881b11cc2338ad68813072c4ff8d88851b069c14644038c8e0d2a1f3c1a307cd0f661ec88550ab222b21f3c67517d50f7e292883e870b0e1449e855112b909e613c84b687b3154c2a88850879f20141648a2a87870a3c2658ab086c30c741b043978baa15021c7cb39162e1b9c5b742e985d22e121c2c5590aa62bd208ec5d30cb618241e989ab0f061e1408e438385ee244a1bfc7650cb50dde30487830e321d2465186eb167a2bb46598b1a866b174c13a865b076616ac2f38334856f0adc775436f89861074291435d8002043a1a8ca15147d0d362f385e515650cfe265850a866b20741f18a7086670f9c1c7425984b21e0a194c55504ed0c9e6a28aa0854f0a9c49743138baa37ca17fc46f18090bc60a48a9285d738741ee8d1e83f707ec4ae854f12a50ba652181f112a50b8e69e82851b45053e591814f14690b8662d8122859f2a1c4e982db1439082e30b8c668403082c10042cd85ee0d32162c9c3083a138215cc54f0aaa2bd2102c54f0aaa298a0a6c14d160e119c413405b840a016a0b5c43b01aa05aa15ac0191561070e22081c30c621942153c2cf10090a562ab854f12590a4e72a8e050a7639920b5c16b02b90a3e2ea8bb88517185c33742898c12196c3c187490dc61c8c359424786760bdc1a88518841b08342a985510a9e24d2106c20d12a21564573420d8aaa155c49d420b8e262d7c2418b4084031c4c5b941fb8aa6155c5c341ef95f22dec5b48483169507466fb81d31c8106b62a4854711b5063e247827082ff13443848629038105e624d8e8e82ef0a240bb416982d2074c0ec8cd682d333440f38de482c3058414282811ac105863768de882930b242064147828e05220a7c1f11281053623884631059052659a8b79091e2d420a3cb2d16922d420a2c70715aa118456e411d8c460bc4299880882130424537410b8d961984204834a8213107453f40dd854e296423387f480b7016c3fb40c98e921d743458c7717d902c638587cd1df1023e2f385e50ca901662f4841f0cb5006600c89dd00b2006406480dd07a901660478bc3016201642b080dd0032042430c85d3169e0c646348ebf06ae042c294890d046a0dbc622410b85a2047403680c11b7d02c600c8109016203745e180c900b200ec2e982930e1a14a4306876b1faa15ac2cb8903047e21b206ec0dd011e01645e185a905a6042c0b880cd08f2053a084c08f0c3a016206ec0c900b2023c00c8bc302120374340824302ea1a02084c0c90c32006401d80dd1886042429481d102fd04265e1870d00b10376104808e8193016404780c9178502c62a3865880b3023c5e1805901ba006405883d508620334169830681bb00640478059178602c41ea8019011e01645e180b108062f0c169808f0076310c0a440b188be187c311803b0ba610ec06a8183060202c4166868b0816073c0b040b1885205140844059803227640478bc30162186400c803b0a9213340b484b9190e0c040c98c7301ba053402c8179028e093c0c785e51fa9063e2e98fb30cb5051e0a181d50c7218cc0688ebf028e01fa0bcc90713ea08044f9414d990e064c25c85d30a92186412084cd05a2050c12789d1029a0f6430281fa81bb00ec0b485d30a92186411a835b0162006406e416982d22f0c04780190586144c218817108f2033417f41698c02015c0bc8bc3188602c430c8019007615240b4817f8cb6274420e89d282d3310c04780190076174c161816913a2274c15a841d142105e600c89d9003206b45e18c430162023c30c803b0ba605e411a835b01b905e61618513029305c423c80cd18e605240c9870502f2328a0b4c2b90d7103764e78f1713a102c6047803b178603546ec85cf02ba0b0c300816900ad023e00c8601031e02c404780dd067e13a4367825b05c103760bf8c52811f063c00c820d011e038c105408f8162006404782c503dd023e10680b1031e006401d828f01aa310c04782eb09aa328c06e828a841b02c40c780190c0213a4613846d191a1f8a058c18f00322f0c058817f0416063c5e180b102ea0064106803b1206153450a89e282eb0b440ba40b18032186401d85d301621dd435c821908161b7c44580191206065c43641ef80322742058c01913ae00640c78bc303de00ec05889d105a210844ec814d8c321524643865b032616ac0a580b71f8502c628982d100de033423f86cf016205320f7cbc301c6063a0e8c54d1205063e00c81d1003207bc105803b0032091c0c78607142a3f520c7c019031e07bc1238bc30c320b440d386b502960c0405b829513de1d644f442958d6a0c0400c803b0c32273c4e8854b0b1d091e0c780191786083628985a90d71082e4eb842113a107be0c780ab1785063e00c818f03a330fc60f418f803200ec0e8801900762f0c0c785130c02) (ReplayFast.packedGroup 6 0xb145ed8c8680db1cd433383771946187c22b8a72805b18045d186170c123b8c15980d90f06175426d8159142613340648ca30eee25c4131818b0059002e036831b0015125e09f80850c12328c3c1871909bd115e3af8f5514f50fee078801f1c8a18d21b3c2ab000e000c3008ef31d5a3b8c2f486090f061c647aa836717462854245897104d2312c4c142ab8d9a0aac1fd415982b20aac4d7441585b2235a1e2c003078a056c64a80c1034a095c20a87cd08730cec0e485fd05360f8611d851a82b7180406c8ead02b63b8a1e2c08101aa3252040c6010326000c7798ead0102284a064c56b01910e0631a83391fad0966042825886cf20742a7898510062a0c2718a7486c329ac2308a6c828308642d9828e800f001c1558140803f007c5d042c383a61b920c5c7df08e2265a085c5d50aae066c7554047862e10e408540238046011c52e818b0046011c04e418b8046011c161836103161ca436f83659556000c50a82ef02110d862a5804700462a92191c72b03f22a2a0c5c18b0587008c023813597f225fa023c047058600642dc8b65008d020e2478082814b17a40524047803204d41778bdb026a006402382ef0d2202dc0018323068f295c533844f14a90c8e09a818b87f2006209ac0471e41025e0c58796808f011c60580470032000c04b85b905de0b441fc80850aaa04d450a84f107ed025e04b80470aaa006400186010c2e0c8c1a38bcd00b23bca1a3c97d00b225e2191c5d30aaa185c12287530032000c50a841901e20c8c1e589490d060cb4240850505b23a640db850d0ed2092a191c617008e155400c80031dc60c0c1c0404781ba0064023832305de025a191c04700321554001809707f229e40388134812f18045d140478032011c1778bdb0032011c1fc86170aaa174c10c871b0816000c34880b70b720b4404b832305460cc648f8def14e50c8e44f8f1711250a8e18183e4808f037415184750bca185c2aa8019000618042e98a15048a086412084190ed6102c19b8a13099a12e46438323008e0c04131810b13090a8e00c855517b6000c30b85d30432102c3008ee31e2e284a07fc0ff068d0656265840b089a2d84375413586060a8a082cde11b9232bc6898135032902460488104851717bc287425d8bde0d92054c33d0661029e05380a88113022475641898aa21dea08dc5ef140903fe0c489488103152404040d99e422992065c25d1f8d025611f83a281070f1422b40478ad60252011c0230a6200ee0118f470032008c2708601142618644c78529008e17f401d8be101060c047c18380810705c4263404780462f84011898f1272138451e801900760c045ed8ee3008e04ac151404781e20c3c19080d90d45008e0118083008e031c0de4047863a008e02380230032138409585ff01e2197c0de40478046020c00c80cb0ac60b5402340cb89c2180401d802318360d9c7718a1317463e0c3cb8a150f0611bc3ae828b14c5008e011808306c20b542b1801909c20c3c19083b901fe04aa011c01901060d841f08321061e0b542b1830109c200ec06580230772046c07fceb91739032e00c808306c200ec27080cb060203fc08d43e185aa158c5898c550b7e1e3c1dc838a87031804771858f1d590d861b084e107c22a3c7c18605083213846178019007604ac2e980ff07010f862708f83151e30bc180803b01fe0f821b0c4e1185e0c0400c8a8f1f060d8449f8497162617347838084892f00ec50a8259054631621b0ccff0105096612c86088517286448e84eb14bd032e16a856306c2011e1dc8f8f0b7e173416a8563008e19d4076828a808f01a4065804686c311140b8832101e233bc7948675068a16521a8c42b06c10a865b2811c81071a5c041424b913a0aac4c0411d86a2196a051c3cb0856028a047ce071309020e270808f06ce020c5ed803b02562d94016408f89c2020c01d852f0541020e04184e117b6006401d85d316ca2a3c0478367048a00b420c86050699023e021856304960474047434d8f461d4c1a643678a2a15442a38a608547174c15187830c12169c62f42a38e32147a150c12b05410a2e35882a2823b010c1dc86b11bfd023e5258f8e8107138451e80190ba6020c406811d1272125c20c808f051608d412083671d420214270803b0699125e01d84e10106047449c880d147a00b208ec083101a0064270803b1626306c180811d0e6a04ac51e86090f061c6424b85230cb5125e49988fd107a2eec3fc411d8b9a3c1a041c4e1023a04ac08e803b09c2006451e861d1272181422285d3151e020c1c0c23504820d9c750834d8c022e8c509834d05b20ff424b82ab149d0d3674c8be9036e12047548c3d155d047630e893909c228f401d8a8f069a0472016c60100590a865ed811a84ff0aac47b412b9dc61074779411b8c023b8c7798ba30f1620f2063c5cb018e238a011c27f0236214c15080230701036611d8ad0802b11f400a80d902550f862e98a1504ea196c1d985ab07c22e6c4cd45038cf60aac2814411879610ac2ff80f10821051639a85d30eaa051428c8504828b19dc2b781448a5314a415583d88a63158c44445298a5223fc2ac89908a5f0c0460d452d887e028a294c5510aa623e2291c5af07c22c9228fc6d7048906460e381910466235a270c4e100311466389856f028d140629e863b1629)))) (q (q (q (ReplayFast.packedGroup 6 0x9c02d8ca51da9009e37f800b07ad007e23a8445062e15fc77f802715263bbc1de835708ce063a00bc00b0dfe201400a84db002e354c497806d088a007c207803f01b2018445181e903b633d41158cf2803f24bc2ab8805168a2e8c30b801f0aae2e8c30b8475008e010423980d880db002c37f8abb027a082200fca77017211c403640158dfe00540058986802b1bfc0cc800b04c6002c37f8bab1746185c756825f0332136c77785ef019e08cc2908a2b1562094c00a8c4f14ee0efc20d82ff01b2211c180874309ba085200ac2d508fa1dbc21f801f002a172c2e781911d35033e37f8ba31dde17bc0058bab0c2e097c0cc85d51aa624bc2ab823303d228ac1298a13099a373c0f886c10216102c2288c4f019e139212fc1990dfe002c12f8263846614841f98ab084bf1bfc5d18617001620142ea8eef142615241788a2a83331bfc00589870dfe3ab40058bab1426228c0cc8cb9190d091e62085d50f8a223447888c511d2233c2a4814884671bfc00588a2841f269c3e842098dfe002c0e2c4db002e354c12684651bb903162aa80c4835b185c0d6409984ae23d404c40c5860603120d9cbff130106562a7852b0bda15bc0ca876d0b2e077c16141ad8e8616c4179419b8bda17bc46040b384ae02cc06a84b68317121c463414f829e2ca459386e1164505f612f8f3482f317542a78162829b32fc0a640c58baa3b4c10c826b08161c6c062415582aa2fca0b1c5f30ade122c1054141841e053c1818af31b9e28ca06dc48b11c102965678ae31466205c0fc8ad68083066c0208ca500b501b60cd805b8baa0502020c5570f3d002e02083f90016010406d8003151e01b451e805b014a057c2ab828f0996058a036c06d008210c407881710afa043401b838082c70ea4125406d8016010406d8ee30c023ab42348421000602940af855700d9057e13f884e820b300c1b040ff9f06285206dc00301fe1042020c105027e3bd400580030082036c30f8557123e248449887cb077e107449189110c12123c64e40db820a010409f8ef50016000c2ea80db00e20dbc30b815b00b608d41ad8331083a24846f78a8082b7224c20e889481b7002c00186090f06056c02d80da82b7224c30787b9114a185c28340e381621f340c840db81b617540cb891102c61f2a020c10501c60102082c0030016041409586011de617a40528ca314250416020800b02b61aac005815b147a0104001860109b60a5400b8ef30bd210fc0e7831706aa3d340818105083e3ab403f862f1d7d056e6468040814b136c34740418016000c02080a51dea2f6c0118193086e04fc06d836f190e36d20acc7f7123e295463d83a281b7328c25683f6814b010400180a4819322143a38ea11f5205f2052c6011de603640528ee280db3e0c1fb40418016000c26d85df008210ec23a806d04ae036c09f82ef01aa05ac21b81931f4a13f46ec81830c6618b454785c10b960c046a4829f0536125416c822d04761d1c75084a10cc2130428b80fd1da61c9c39283fd07a501b6020800b09b601b404080170045020623a8171019e1a541e8406d8082002c0ce82d68083002c001804104ae036c09f82ef01aa064c27e815d0c762a3c60884370cb632a476940418c02002c00184db002e008c61a8ead1de60c042f4841f106a284a005c08100160b442dc8c950082095c2f0800301820dc41fc806d00d311dc222830b00d20562036c0030016325416885b907f20dc40608ef50102010412b85e1088a01b4034c5fd0f9a0cec1238069166d02f62fe82468103002c64a80d505a216e40c980b700060fe424b40698002021a016c43f08f60c5c188835503020892005c0bd075200b4102800a805b180405e8ba31de6000c756841f09161f2438e856705b201a40168ee280d3000c2f486090f020f242fe83bf1eb606b419680e1080d00b621f8178801701a477985e9017a000c30084450102159423b800b019204ac7718609077e1e0c3a48a13005a2e3c34540c9862e09bc1aa81c70449020603484451de602f4001860109b603640528ee308ea007c01182d50389007e2fe801f06a606cc75c826d038e1972034c0031de617a43008ead083e18243c083c9017a01a4064808102be0d9a064c47b087e3bfc21283bd064a071c4e68393166d01a60018ef30bd21804756841f0c121e0c3a480bd02b60f140348022817b136c06480bd08620fec0c5855f04c608ec524418b8496179c26584db019202f421883fb000618041048ee903163b8c06c8f990e920d32104c43101e2008c0058380817b032405e82058c9a157c76540bd8192082405e41c5819e0c1a05ecef30e6a032400182050aca11dc05e812b1dc60efc01641598806009a05ec00b088a0c5c0ac81c5017908162228ef30006180406c8023040a02940c98ee308ea0d4c13781811746185c05e830104960b7c4b886fb1da502f634680bd0cae0d52112cce70cae060a0acc47504dd03260018601019205647748ead02b63b8c2b2806f08422e8c3cb859d077a01bc09681fd086a13e46238345108d062e2b282250466098a0acc0c903160562131c04307723a620c5c57f02e6257a0acc00309b6056c011842b07f5032600186011d5a3bcc20f87350c121e047508a1317462fcc2b9824a80d3284c5e2868a802b01a400a406d8326035405b806d1b6a) (ReplayFast.packedGroup 6 0x5ea01bc73d0e2d007e01f80cf00de007c2178c41146e24bc67f843101e23c140b88ee9157615f4549810d133229dc2a980370782118c05b80bf04ea0ecc1f283011f41007e01f806f088633fc51b892f17462a1455d855300ee007c4cc8a77077e03642378a93091e11fc138407780de033c2228b4f18d20c64201403f81020ea403780cf0c3a02042fe806f019e110c5d18617100a24bc126846500ee035c06c8061088a131c01f819317aa0e8a03bc06f088624bc55d855308ca09345d18617100a28f40b2807701af01bc12180ce810301bc067810b0bfe10c40788f050cbe2c4c06785dd00de042c07885ff0cbe02042188443100a2e8c497824d08ca2aec06b80d9020e00fc030857d021a2f6401b8e2301bd042e03780cf088604e4326892f1576154c085813c827301bc09c8296827b11941268ba3167e201451e824301b201842398445098a00fc2408bd51716082a09cc0cf00de110c2f1810b974609342328abb0486041e497855302ca185c4028a3d00ef01dc06c806108e62f5413a83a306f604e4135898681ff257442283a315e9038e18e868c819f01bc0058447155101be00586ff00de000c09a815f01723bcc2f480e30b1a032406780d90ab23e0c12c40e380de1bfc005813501723ab404780ff1dc611a407140ff80de1bfc756800b026a02e4779841f000617a430487850ba6031461d80d9147a0e2478d40e382be023c2a98ead1de6107c00180ff174502e621a80d71e0a00ea037c6ff001601bc55486410dfe01bc0058aa90102266449780d701b2156405c8a371d5a119455d83b1188208d4332859907e6122206bc3190ac217fc07884350cbe3c140da406f8dfe002c7568a37125e2aa405c806f182e16344cc8a77019203642ac80cf130e09d41d9855b1dde106c41e826519060c042f9817f1561033e30b8ba2819317745a7831911da33a41e6864f0b9617142df86751e7e0e4205ccead181a11a4631406f8dfe2aec51b8ead0192266453b806f01b2261c777841b1526186c241818880df29dc4cc892f1576154c75680b9130e002c5548561146e3bbc549841b090601ba05cca77125e2aec2a98ead130e201451b8eef01720efc20d8c411f85032637f892f049a11940058aa9063a30ec21f80c5100a036401f806117aa2f5c0b683a2818b10fc18e8561076a073c23d8b4f1f82089419940b182c62aea04bc0971515029659d883b148a07e45ac408186a210ac782407b9d76019a037c3c115e209c41808f7080d31bfc02dc00b155101062a985250ade1d1463c4015891612c436a8ad8801f2dc45b6873116d5002e00a83f9002a016c005837109ae095c21c400b80b6003c00a86ff0016136c03484ed008201bc7dd81870b2501be1f6804189b63e942768ef5054e17f412b85e108ca0934037816b00823baa037c4db08aa31040c98ef504ae17842ea863b04e601bc0408535048208d419b835b00f6053c052846b082624dc6e7893c814b136c22a85d5046a01ec7698c870282256a040cc410baa10ec2068183046a0c041ad8ed30e2a11aa037c63b0c5a18cc31c84db1f4a17f403f8543072a3afc60e831b0fb901a600a800f00b6095c2f085b90d223e5431680c101c602c401082fb05ea029202dc00f00de081437f800b002a003c02d806f1882325406a80c1034a0dc40c98ef504ae178426d873f00d20f3c26d873f05720202037c05b002a3bd400786ff0016136c276806f01a20354013894b09b6032419580c4819315741b640c586820296222834a810314d4769828f09962512037c4db0dfe005412b815d00160fb4013405b801e1bfc00a800b09b616e434886390c6618ec1688027008e1a6407b8298804f1cfc01340478c9a08e411584ae804f11941268016801f00541fc8015001e325405b86ff00163bd406a8a9f150a201453b8a2b0dce1c5c1138a92801f00541fc80151dea011c0078193004e1bfc005881f054e175426d8c4100de24bc22a827714560fac0838dce804f136c023805b001e13b437f800b002a3bd415382570baa0354620815d004e303424d81ef048e115431c863b007a011401c81ed04820e6466f8721014a0dac176400f8dfe002c00a8ef5054e175426d82ef188201bc497881f08aa228c13b8a2b03d20794007405b808e002c37f88a30a422ac2023c05b03261bfc00580151dea0a9c023881f190e01be37f800b156d011e0c98ef504ae136c06a815d0c76011c036c4d5004d011e6068c41054e011a02dc6ff002a3bd400582ef103e0a9c451892f032e321c55b4047925e155c1e140278bfa0a44013829a802f160c00b40419a9a2fc407c81191d923bc2013c1b1047609b200bc4891c91005600586ff130e005437f800b002e33fc55d813d0dfe002c00a801719fe2aec2a78ba30c2e009c0208a77008e03642378303018a03241338269156212541d4874f1dde0ecc1df82a2808f1594037836c808333fc55d8171191a3ba406b80d91dde04545498a13091e116a013c6ff0016005467f81c4803f06740404017802a005c10286ff003e002c20b401f802a005c00586ff100a2d145d18617003e29dc23880c501b2159401385c71575009e23880b90c2e1bfc005854f07ae016a00fc01700161bfc5d18015003e081455d401f802a11d4222800b0dfe20145a286170baa153c00f80d908e6)) (q (ReplayFast.packedGroup 6 0x8c44a58ebf004601ba01fc00704ae32540ea8fa51dea002c00485fd001e011401f805b053608ec3538445049a00e444d806980f205a202dc1c9001100fe0058c9516aa02741ba8aa9000608444a7803e808b001c64a825703aa00240ae863b00d9003e5ff8009800e3bd4003800f001201140d58081001e001c0228009003e064c02d807f00d22f6c39a80030ba602dc03b80710c2e056c1a383c702b2107449080950ff101de5ed80770c121e0c38c845680ff001c00780450356002403f808181820f9a03fc007001e007c022805b174a064c37f824d08ca160c2448c41002e31f468280ff094e12ac1ef407797b6130c4998a1514f1016e0048007001e02dc00f806900ee000c39a8243010a18243c1871900b501de0078009000e01140d586ff003e030412183e7049a11942c18489093607bc723406980120354003405b89fa2a3c40e833508ae29cc2a6891e808b002400384d9001d002600386ff001e007c12b81d502ba13f40c981a303560114004806907da016c2e98003027e2f6c03b8939023a01c41e3861702b2107449087f9012a295a03bc13f040e0f640ad865a80b7064c02d4069803e090a02dc92f188211945328a7700b3175c1d18804808f15ac5564045800e003c12b815d0c7205cc02285bf008e28340e04047800e003c12b80450b7e07540d1815d0c7203b45df4045800e003c12b815d0c7207540d581a301020c3c626403f827e196a00fc2d1034e16e2007c007001601dc007801f192a02dc554800302122aac04b8a6e805b23740018068804f002c1ba8aa900062aac53f844f14dd007e00580770dc6003c5aa8aa9000604fc08487ff14de11c41bf400f801e001c03b825701aa057464a86390c66007c0238dd9176e235a00fc00b16aa027455480030ffe2a5c53f846d0eca0162007c00700ee002c39f800f192a02dc06a805b0ffe2aac53f802d14dd003e0038077001e009c0c9800b124e093439f8b55007e0114222801f03a201e60848aa8803f22fc46e88b5083a2d5439f87c111be237445a88db033611c400f404580162d5401f802700fa00040228ce0807f03ac371873f06ea00fc09f8085129e196a013c00b124e093439f85b90d223e5431980b7004e01a4387823103fe01e4780807e80d322fc3e088df11ba22d4016c471089d009e34880b700161b8c1ba8069129e0d92007c007049a002c371807704ae0bbc06a8b5502ba18cc31d802d087e1ca41068353056e0a442e089cd05360b6425080270ba604fc1208ea1001e130407e872711be0ff446c400f8e522d542e982411d4209d41db800f028a029203bc0070bf201dc04c83710bc2095c64a80fb0ca2189c17e80f9059901de05985f90892194431386331dd616e4068822080df20e45218b5706b20ba408b8d8680d32dbc5bf8b89071e2ce45c386ef0e2d00fe5b78b7f17122ce45c381fb02c5007e2a98288800f001c221800b007e01a400f80c705aa11140d0878f017e0c1a034c007088a007c0058443007e01dc034806e80ef158c2fe8795169e222426881a101960c842c8854501da0a740878a4b11f6029a037c007088601bc06c80b1003e002c01f8ba3010601dc0634083800e110c062801f001600fc2b18a490ace02ec50984cf010501de003844300de0364005803f063a02c41808ba3018a023c2a880cf08de0efc4cc861716ca1a2410c871b1eee0f92037c0070886002c01f801f0632031a01fc1351551001e00f803f000e01a60d0856300d206fc0e081a900ed01a6190830f00de1e3a003c01f007e158c03481a1018e0c0437f8ead01720c84187878f019e001c04080bf01da3cc405d8089022a2452063c563097a06fa05cc31d018e0702034c0b9007e190403440b9807e01a43638ead003e02c42c68c17090a001c06780ed0b0e210458980b90bfa164414e80c9174502e601f80690d8e163400380cf017202c400f848501da161c4208301107a1c5c7508ead018a2e8c2458c01142502c67798a8480d3007c01f81a1003e00fc2b185dd00d217f426886ff1ec62d3c44487951d5a023c4cc80d907e615142c883b1000e03b405880bb0686186c4a3811f0ace388c506816506fa09e40018b44819f3b8c53b40bb9e362a4a058c0ed017501a600f803f0ac601a40658f0680d31bfc03480b1000f3ab40038f6b150902c637f80690161032616c828a81632e8c59f80b9018a023c50985470162000c15040b1817226647568a85168a02c2034c03f003e158c034831d1e5a14b2062c24b1561023e0478aba81033ae4040407789a601da05cc2ab103d020601080ed0aea0e2a03bc5ff1d721914010406f81e618d2034c5cb14763a6a01fc00b026a01a201dc61700b2308420f85890e8100d62ff817c803f002c00f8035017204d201ac06f006a33fc00f803f00de18045d1815f1e42156401d403f806a002c00f80c9026900d600f8ef30bd2002c09a800300de111401f8f2100ee11e461d81711dc604ac23783bf0e9a182405b8781022604341e4803501c23a94793840080ef007c01f806f02be023c2a98601174600ee51e8ef3000600ec0958503142900ee51e800b026a00ec22285d308ea1a6c18e8fc101ba3c6c3658415176100fe0378445003e023c00581350006180412180c5169e12fc095824b0902289c5d1400988ea10ec0048e9b062a) (ReplayFast.packedGroup 6 0x185c63787a30f4a1cac3c281f900d62b5c2b7846d059205e463787a30dba1c643d483bb00d229540488a5c80d30b24236848b08360efc00883e3061212ca032c48b0946302c54789e7145e202c16d84f305921e8c3d280630f0a0194035806915ad01ae2f7841f00721822034c4a307ea126c048844915820b944664065901e2b4c57589eb057e28c2031c5d50ad901562b48547099e18642858753089a1d74122876d0249013600380ac807f001c0fb403d800e315a01cc41f04b900de30d8148806b0b1c01a402d805a33740ec8dec8067226400386e913ad002e220800a8053001c50140278bae082a012c9830ae626f200cc5db0bc200ba009c00713c1003e06682e5001e039c009803719b5004e1728001001e039c6f480191c4202340098db310da22943d587b902c20a1c06a8613112636442388151004e19ac338867307e209ec364816f049212341d78f3c8033003c1728001004a03dc00c402580920b94000800f01ce37a41308db3005200e401286010066044430987508073341c12686c503fa1d440314025801e039c1728261000237a46d980291a0e0094338827d0072058415740398c2600f45f7857880533eac4a58ddf03fa05dc0144013811a03dc09d8d610026364201bc2e5000203e400cc16110d9003e1728001006e04840b4803f0072013407b816113c6033428980d501a2114c1ea80550452277c126817300ca2ae400c852b0a9e06b418189e1001e273a032c2d102ea158c0d38f1e80ab14fc00c89e0807300041728037007e03340b28169100e00e466881e31ba23eac0888cfb0c2604c46c14039839a0a040ec89bf1992084c66a82bb1986184c088403785ca000401b8de903b6398a01bc103007200dc6e4403980720334172800101f205844df81db03ca37441098de305761b146c14037800200dc02a80931a850156172800101f205844df89e305ba03544e880cd07aa1eb405b826100d235ec03283ab00a901a61ce80651af500de07c80011a86024c6bd82e5000203e40b089bf13c60b7406a89d1019a0f543d680b704c2019401b8d4280ab0b94000816107aa278c130805500320ab202ac6d3080a3aec35480e900aa05ba01bc3a1073e1f2415689e10da62ffc75d89db0ca603a401b80a08073000401c40658dfa0fc422786d3055901366d281d9198900fe6f481d919b500f617280331ef21d4201cc1d103d2076c6f24001846e00f4000822b007208c401f8edd109e087c75e403f8072039a01ec00103ba27fa000c0390462314c17280e7007e06044ff822b000208e427d8e2119b63994046803d05a20694284801911d2007447882930aee0de417c8e4b06c6393a01ec03904620b94073803f045638844ff8e05109e080c683803d00ea2d3c03e403f98a631cc01c823105ca039c1158edd109e0b4410e806500e6052a01cc22b007200fc02681e503be3902026c0011bb607a46f0403f99ae07a4672403983ce07b41158e40806b133c2b9801b8a9a07c412a803e802f005c219801b037a06fc2e68639028600ba00dc01708660c84187801b0c72168c017401b86920c841a2801703ae3e4433a401780360c3c00b8eb3086600ba00dc433002e10d41a583391d6600ba00bc017068a0d2421980010bba17ec18c8035009a0da42c184ff0072006c00c847e809b00e41a28349056a006e00d80b4806b005c277801d003600e4219802f0a1218cc7654017803a006c219843501de005c4208ec5006a0434248802e806b156c76584bb0939005e21980010bf600d400e801b014610d401780190912160c558801d00361ad4248824d08ca005c72182e51ef20bac5938525117100ae0458ba900560132033c5d50a9e090202bc00700ad016e223802e80ab122c5d78bf280a3055c0a9404b841e269c3f040458ade17c475083050e620a0419f400b81aa002c0e1403f85b60af2005c5cf0b82002c0ae4031800e2f0a017c00718a500b60ed81ed199d009e04580508047106c193401f800e0062008c3bf0bda11a4245841b17e6055466c87a30f4a1ea438c844b07761b9c1ff84b30062019c1978132800b0b94002400f8c960b9a005c6330ca1002623e8f42800f00241fc800680130024007800b181e00443138b01045a1ada008c0090bfa002c268800704ae1784007898f181e068c21181c9015d002e0038009001e17f412b801f0c52189c0088007001600240078be5003e18b42dc8001007e2aa200fc0070012003c5f28ef504ae178400f80b701a2030406a87cd0a4e009c1f684450b723a9c05e81f3005e040c34c401f800e0024007825702ba007c11c867c803f18cc31c85fd00232edc14d400f8022001c007801f049a00242fe8ef50046189c31681290b7200b4000811908ca00fe0018086805b17f412b8bf1053603e44a5804a8047004400780090bfa001c12b85e10e1200b424882f705fa2f843f88001004500b6268825703460642011c5fd09a2095c2f081c70e12388c03583e901520d3a008c00704ae057431c800f03aa00242fe8795061e072402a400f800e00fc060800901a21f342fe8257001e0dc402d829b06760f82007c007007e035405b8ef50012095c005824d001e00b4013844500222fc407c80688023001c060800901a21f3406a8ef50bfa095c2f0800b038e353403e84910c7218b436283830022))) (q (q (ReplayFast.packedGroup 6 0x28ac49786f3156d000e00b82d10c66001c00a8231003a003c154818103aa035400182831ef2114c7bd804f059e00a402e80fb0002111c0114029802e0b44169894a800700540c0801705a20b4c00382e5003a00a4001894b0ec5000e00b82d105a618cc009800f055224bc498892d12221f2c02789210006111c4924029803a00541188dfb03be375200ec22b0029005e017801708823af4007803d002e26242f88441002a001c0008013130a016c4be823117fe08ac11c89ff1302087c292856f11ee129411f81af18fa00a200bc00f007a26242f880131f9a26141548987002a06dc0038bff0892072c4c08525032a25fc00889750342260c7c18054802b004c007801503b6074c1408017007609347124017801e00541428281037600f400b802f130210cc22381dd131225e44be844116fa25da00bc00705ca0b4400780150502074c0ed8013055201440168e2501f20574080822f0b86399c22e81230911005600a80490e4e08b400a8049001e0aa4003802d1ef20054024800f03da01443938013049a331c01e8433088e00740154015807a005400b802f0866111c015c98912f225f4245849b1bf1005e00a800f000e005c0158015001e0aa4003870508660b947bc8dec80570054669800f0552001c6c2802b01fa03e46d38d1b05ca04bc6f68f79100e0404170402b802a003c003801785ca014200ac015002e003c15481e903ca004c01e8987157614ac2928abf00ae2ac430b80ab00a61c345a780e514ee24bc53286cf00b1005e009803d0056111c2198013001e001c2248bff02463af42e1863302ba03e4172849f006e1df200ac00f198e1c9c00a802d0506330400b8013007a093400e802b930a14940d9401d842e001c0cf81a508661d2c2844017802a00b400782a9000e3de200ac22d0e4d004e00a800f0552192400b872f14ee003c1548649002e004c07a8a2b000e3de467f8805043600aa009c00f0552192400b8cff079e28ac00a80071ef220143268445157e185c0098aa9085229dc015814d022e086c27a848107de1c0401c8a64802f004c00782a90c922aa42ea8015157e17c430b85e1000e2a7c00b8a77003a0b4c0668c730d9e14dc0c9824f04b63de40188ab1081206ec26585211a3200d454284351bd20f741ed84e6806b0efc245835e8063170c2e485cf01360cf419d804d1e7e144200ec649001e0aa44028a2b0c92003c1548a9f157e0afc0154017801e0aa455f86bb145600ac15f8804802b19240174013801e0aa401e80130c92261a009c05f001e1924154892f157e156c009888915622adc01a8a2a8027003c32482a9000e004c09b89ff05ca3de400b802c8027192402681a30356003c15480130c66142400e84e88027068c0d5892f157e185c30e8a9f0ab616342da84e914ee1b3c00e85d717be20142848fb9074e2992007c00f003e004a008c3191dca16fc091400f800e1124008800b088e10cc75e81230c66170c0ae8929001d004601e8007006225ac5ff844912ce14fc4b68969032a15bc4b280910866111c082896112c625f420d801507620042005c441001603542e085c30de100f601e804109460a9400389e3000e3bec5ff844913b610cc29f84f713be065429289d91d1e0244494404184c2111c019402b800e275401582a512f62a541548a9317fe112454684931516065429f8a9080570aa45498c9703260a944bd8a9505522a4c2e185bf0d9e1fec0208a8b051a248c30b8449012214fc7af8a6b152200ac52c404185522a4c2fa8a8d152a06543248a90807317541944021884e2e0a002c3cb000a280431883a5009e00ba002c021061a0f2c7bf800501aa3e72002cee90afe00e401083cb1efe001402185df0082063478f862f03d600ba020c5f7005d00e618686f700423ba40218637071a3eda010c005061a0f2c7bf84270bbe01040c2802101a603bc01c810e80833ba402080ef0186049c79840418bee0c341e58f7f0042067c017403b800e0b92002c57f000e18ac5008369000900e61a28349056100de0a38525040100ae2eb80948053185c02040278372099c30b804500cd003622f817b0209000e245846d000615441d884a307ea17bc1648029004e15c430b80370a72046c25a82dd04821b6c13a83ad02ce169401c82c9025a00ac03081311b32184c6ba8fa31e461afc006809f03ea0b02015c373070e3434015861519c500e61fa849e806f128c1fa849b00060ec42458ca6804f11b424585ef07ea128c01340298ad6009e105849f194d000e0138003006e2ffc0144037954617542a78037151900a616480390006122c01d87a309e6011c2ea854f006e00a2023c007141500ee164803908da185c395806303f22d5a013c003059211b4637817906461e8a001c03b0122000c5a78585059211b424585ef00ca009c08b80470cf1009e5ad8b030a8e15ac013406587ea128c24d858500062d3c01d85830122136c164846d0916185c2b78c6f196e1e8c3d48ea104821b7438c872b0776151c0fc8069160900ee0018b4f0b0a160c5a782c900722ac463787a30e5607e42b7846d091617bc1fa84a3000e280c16d849b16c632dc2a38538800701b452f8bff000500e6236848b0c2e00e401d4003859211b409686170006045c0fc86790e5a15ac3c2806b15e5000e245806515ae000c01d406d8592) (ReplayFast.packedGroup 5 0x6e32480248017001c012843305ca002a00ac00f003a106c44c400b804a112400581231d7a170c319857902b9002e012801b0046006c00a801f0832002c24f802902e6198a014c0cd06ba31ca005c0250006006c0058015003e23543248bff1142234c11c84090ade36e416981728017009400f800b000600540b2802b004a008e22480008043000c452401b803e000c00a801b0932008200dc01b004a000c0058015003e09840b28023005200ae20c810d016e00ac44c402980520092015c8a5001e1b4400e4023800621cc43b8881007621c4369807b0da1006e012801f0006002c08280150036008c012801b005311240b0401b804a006c001800b002a007c01482e3003e05ca014c87310ee106c438401b804a1b3c2e18a17004a007c001800b020a005400d8023804621da00dc01f002a000c14280130936006c6f5402390e61b6444040219ac6006c0094015800e005200fc4470049006e00d818b1179006e241848f11a900660488024801b07740124009860200d2002c021000e0f2c00b8005084e006400f80ab01c60c7400486a11eb212a4612804b001a02dc2648193009a00f402080290035007e00f839b00461d9c24e4023803e0f2c213876901f2319200fc021005e109c2c08005008e00bc00f81930a01007e213802f0b02008402b804d0996005c0028043079610b40168041072d006e0118037005600c401c801f0035006600c80d5005f00840174019884e004c30d8021079632ec016869d06021a840028017008a011c00c8057009a1cfc1894019884e1a4c315869d063e0f2c19e8769013603bc00c40298bb200a42db4001800e000201ac41b006900ee001803a80370b1c00d403588d20552016c049002e003c238802c8053094c1288034804b000c014401f803e0092026c01f1561012e00f804a8093007c2064047803e0a9a022c01f0709010e00f84588083007c620403d803e30e201dc01f055d00e600f8972806f007c4b54035803e272a018c01f137900b600f88048057007c4804029803e228a011c01f156d007600188948033006465a4017802e10f4649879a802f073c06a802e802b000c07340138006225a007c8930007003c1548029157e17c400380150462005c17280130472000c0c98f79157e2aec0118ab7034e2aa4295823c8007003c15480030052004c00a8239000e005c11882e5003a052c63980d10446008a014c015000e005c0018bff0811000e00380150462005c17285e10026003c154862d05a2000c2e785c3134208e40144003802e0b443198007002a08c41728013001e0aa400181cb04723b9c011402997fe008e55d8abf1ef2)) (q (ReplayFast.packedGroup 3 0x840058003003a00a401982cb11420ec40038017002204140bc8024800f000c4484005800e007c005800d0052000c01088a10ade0014012801b006600242308012801300a428e8003004d00160058023003a008400c8563000a006c00785bf006600240e0402980062272013c85d000621b4013889c804b000c44d401180220092011cb830049007e29f802480370784012401588920092002c123004900060128449004a2ffc002801b0006001c005889d10da00fc45080010ade37d4744828104763962002c025088e0094219800500060052002c02517fe006c005800501220074001889d113600fc45080db0065) (ReplayFast.packedGroup 0 0xa800d0036007c00080050046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27778 : (runProg 6 (evenMask 217) (s27778,get4 s27778 0) p27778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h32 h64 h69 h76 h84 h87 h93 h96 h100 h104 h109 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27778 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,(R (R Z5484 u109 109) u117 117),Z1078,Z1078⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨Z3071,Z7642,Z3071,Z3071⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R Z5101 u84 84) u127 127),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R u28 Z1346 28),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2401,Z6576,Z2401,Z2401⟩,⟨Z3385,Z7837,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z581 76),Z5206,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1712,(R Z5761 u109 109),Z1712,Z1712⟩,⟨Z2623,Z6988,Z2623,Z2623⟩,Z3649⟩,⟨⟨(R u65 Z840 65),(R (R Z5347 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z5856 u127 127),Z1937,Z1937⟩,⟨(R u87 Z2858 87),Z7298,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z3858⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5016,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1125,Z1125⟩,⟨Z2254,Z6268,Z2254,Z2254⟩,⟨(R u62 Z3192 62),Z7701,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1392 u92 92),(R (R (R Z5637 u32 32) u96 96) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6664,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3456⟩,⟨⟨Z624,(R (R Z5238 u32 32) u96 96),Z624,Z624⟩,⟨(R u100 Z1754 100),(R Z5783 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2670,(R Z7123 u104 104),Z2670,Z2670⟩,Z3716⟩,⟨⟨Z897,(R Z5386 u117 117),Z897,Z897⟩,⟨(R u7 Z1987 7),Z5910,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u104 104),(R Z7397 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5050 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5571 u93 93) u127 127),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u76 Z2284 76),Z6368,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3231,(R Z7728 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z469 76),(R Z5160 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1472,(R Z5709 u109 109),Z1472,Z1472⟩,⟨Z2503,Z6751,Z2503,Z2503⟩,Z3530⟩,⟨⟨Z682,Z5275,Z682,Z682⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5810 u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2741,(R Z7200 u116 116),Z2741,Z2741⟩,Z3760⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z5420 u93 93),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨(R u57 Z2089 57),Z6008,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7475,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z267,(R Z5078 u84 84),Z267,Z267⟩,⟨Z1288,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1288,Z1288⟩,⟨(R u62 Z2351 62),Z6464,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3328,Z7791,Z3328,Z3328⟩⟩,⟨⟨Z493,(R Z5184 u84 84),Z493,Z493⟩,⟨(R (R Z1577 u23 23) u32 32),Z5735,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2579,(R Z6869 u104 104),Z2579,Z2579⟩,Z3594⟩,⟨⟨(R u7 Z723 7),Z5317,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,(R (R Z5832 u109 109) u117 117),Z1894,Z1894⟩,⟨(R u126 Z2815 126),Z7261,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3806⟩,⟨⟨Z982,(R (R Z5441 u32 32) u96 96),Z982,Z982⟩,⟨Z2157,(R Z6084 u104 104),Z2157,Z2157⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7562 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5002,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R Z5495 u117 117),Z1082,Z1082⟩,⟨Z2226,Z6208,Z2226,Z2226⟩,⟨(R Z3092 u64 64),Z7669,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1352,Z1352⟩,⟨Z2405,(R Z6596 u116 116),Z2405,Z2405⟩,⟨Z3413,(R Z7845 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5216,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1736 u36 36),Z5768,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2634,(R Z7020 u116 116),Z2634,Z2634⟩,Z3670⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1956,(R Z5862 u127 127),Z1956,Z1956⟩,⟨Z2881,(R Z7341 u116 116),Z2881,Z2881⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5020 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5518 u32 32) u93 93) u96 96),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2271,(R Z6288 u116 116),Z2271,Z2271⟩,⟨(R u126 Z3197 126),Z7708,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5141 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1403 28),(R (R Z5641 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2461,(R Z6680 u104 104),Z2461,Z2461⟩,Z3471⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z5242 u32 32) u96 96),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1758,(R Z5788 u127 127),Z1758,Z1758⟩,⟨Z2677,(R Z7153 u104 104),Z2677,Z2677⟩,Z3733⟩,⟨⟨Z909,(R (R Z5396 u109 109) u127 127),Z909,Z909⟩,⟨(R u7 Z1995 7),Z5950,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z7439 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z5057 u84 84),Z141,Z141⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5578 u93 93),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6404,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 Z3301 126),(R Z7732 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z476,(R (R Z5167 u84 84) u109 109),Z476,Z476⟩,⟨(R u62 Z1510 62),Z5714,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2507,Z6802,Z2507,Z2507⟩,Z3550⟩,⟨⟨Z701,(R Z5289 u109 109),Z701,Z701⟩,⟨(R u100 Z1859 100),(R Z5815 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2777 62),Z7224,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3776⟩,⟨⟨(R u87 Z961 87),(R (R Z5427 u93 93) u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u57 Z2102 57),(R Z6024 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2960 121),(R Z7484 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4921⟩⟩,⟨⟨⟨Z290,(R (R Z5087 u84 84) u127 127),Z290,Z290⟩,⟨(R u28 Z1300 28),(R (R Z5608 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2360 62),Z6480,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,(R Z7817 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5188 u84 84) u117 117),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,Z3609⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5324,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5837 u109 109) u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2826,Z7274,Z2826,Z2826⟩,Z3826⟩,⟨⟨(R u28 Z988 28),Z5457,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2171,Z6108,Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z7601,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4958 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5007,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1102,(R Z5502 u127 127),Z1102,Z1102⟩,⟨Z2238,Z6232,Z2238,Z2238⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7676 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1381,Z1381⟩,⟨Z2417,Z6620,Z2417,Z2417⟩,⟨Z3425,Z7850,Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5222 u32 32) u93 93) u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,⟨Z2658,(R Z7030 u104 104),Z2658,Z2658⟩,Z3690⟩,⟨⟨Z859,Z5370,Z859,Z859⟩,⟨(R Z1972 u104 104),(R Z5868 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2890,Z7366,Z2890,Z2890⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5037,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5536 u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u76 Z2275 76),Z6308,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3202 126),(R Z7718 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5148 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1449,(R (R Z5645 u32 32) u96 96),Z1449,Z1449⟩,⟨(R Z2475 u64 64),(R Z6696 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3500⟩,⟨⟨Z654,(R (R (R Z5246 u32 32) u96 96) u127 127),Z654,Z654⟩,⟨(R (R Z1787 u3 3) u36 36),Z5796,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R Z2689 u36 36),(R Z7166 u104 104),(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3739⟩,⟨⟨(R Z913 u84 84),Z5405,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2044,Z5968,Z2044,Z2044⟩,⟨(R u57 Z2945 57),(R Z7456 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R Z5062 u84 84),(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨(R u57 Z1239 57),(R Z5584 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,Z6424,Z2308,Z2308⟩,⟨Z3317,(R Z7780 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 Z1544 126),(R Z5725 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),Z6814,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩,⟨⟨(R u7 Z707 7),Z5300,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5820 u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2786 62),(R Z7236 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3784⟩,⟨⟨Z974,(R (R Z5433 u32 32) u96 96),Z974,Z974⟩,⟨(R u121 Z2123 121),Z6052,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2964 121),Z7497,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4935⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5092 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1322,(R (R Z5612 u32 32) u96 96),Z1322,Z1322⟩,⟨(R u62 Z2367 62),Z6500,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3355,(R (R Z7825 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5192 u84 84) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1689 65),(R Z5747 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z6942,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3620⟩,⟨⟨(R u76 Z797 76),(R Z5337 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5842 u127 127),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z2833,(R Z7281 u116 116),Z2833,Z2833⟩,Z3830⟩,⟨⟨Z1032,Z5467,Z1032,Z1032⟩,⟨Z2187,Z6136,Z2187,Z2187⟩,⟨(R u57 Z3031 57),(R Z7621 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5011 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1114,Z1114⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7684,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u92 92),(R (R Z5633 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6644,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3441⟩,⟨⟨Z615,(R Z5230 u93 93),Z615,Z615⟩,⟨(R u100 Z1750 100),(R Z5778 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2663 u116 116),Z7098,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3708⟩,⟨⟨Z879,Z5380,Z879,Z879⟩,⟨(R Z1976 u104 104),Z5878,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2902 u64 64),(R Z7389 u104 104),(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5045,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5561 u93 93) u109 109),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u100 Z2279 100),Z6340,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 Z3208 126),(R Z7723 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z459,(R Z5155 u84 84),Z459,Z459⟩,⟨Z1459,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1459,Z1459⟩,⟨Z2487,Z6708,Z2487,Z2487⟩,Z3517⟩,⟨⟨Z678,(R Z5264 u117 117),Z678,Z678⟩,⟨(R u100 Z1793 100),Z5805,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2731,Z7179,Z2731,Z2731⟩,Z3754⟩,⟨⟨Z921,(R Z5413 u117 117),Z921,Z921⟩,⟨(R Z2055 u36 36),Z5984,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2950 121),Z7460,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4908 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5072 u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2318,(R Z6444 u116 116),Z2318,Z2318⟩,⟨Z3322,(R Z7787 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z484,(R (R Z5179 u84 84) u117 117),Z484,Z484⟩,⟨Z1553,(R (R Z5731 u109 109) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z6837 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3586⟩,⟨⟨(R u7 Z716 7),(R Z5307 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R (R Z5827 u109 109) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2792 62),Z7245,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3799⟩,⟨⟨(R u28 Z978 28),(R (R Z5437 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2138,Z6060,Z2138,Z2138⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7513,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5096 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1338 u92 92),(R (R (R Z5616 u32 32) u96 96) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u126 Z2390 126),Z6524,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z7832 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z574 76),Z5197,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1698 65),Z5754,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),(R Z6957 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3642⟩,⟨⟨(R u1 Z817 1),(R (R Z5343 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1927,(R Z5851 u127 127),Z1927,Z1927⟩,⟨Z2842,(R Z7286 u104 104),Z2842,Z2842⟩,Z3837⟩,⟨⟨(R Z1049 u23 23),Z5478,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2194,Z6168,Z2194,Z2194⟩,⟨(R u121 Z3048 121),(R Z7630 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4982 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4988 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,(R Z5486 u109 109),Z1079,Z1079⟩,⟨Z2213,Z6188,Z2213,Z2213⟩,⟨(R u28 Z3080 28),(R Z7655 u104 104),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1347 28),(R (R Z5622 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2402,Z6580,Z2402,Z2402⟩,⟨Z3386,Z7839,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5209 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1729,(R Z5763 u109 109),Z1729,Z1729⟩,⟨Z2626,(R Z6990 u116 116),Z2626,Z2626⟩,Z3651⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1948,(R Z5857 u117 117),Z1948,Z1948⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7328,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R Z5017 u117 117),Z35,Z35⟩,⟨Z1126,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1126,Z1126⟩,⟨(R (R Z2267 u12 12) u36 36),Z6272,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u62 Z3193 62),Z7702,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R (R Z5638 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2454,(R Z6668 u116 116),Z2454,Z2454⟩,Z3458⟩,⟨⟨Z625,(R (R (R Z5239 u32 32) u96 96) u109 109),Z625,Z625⟩,⟨Z1755,(R Z5784 u117 117),Z1755,Z1755⟩,⟨Z2671,(R Z7126 u116 116),Z2671,Z2671⟩,Z3719⟩,⟨⟨Z899,(R Z5389 u127 127),Z899,Z899⟩,⟨(R u7 Z1990 7),Z5926,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7414,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5053 u117 117) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1204 u23 23) u32 32),(R Z5575 u93 93),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R u100 Z2285 100),Z6376,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3232 u64 64),Z7729,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5162 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1500,Z5710,Z1500,Z1500⟩,⟨(R Z2504 u104 104),Z6775,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3531⟩,⟨⟨Z683,(R Z5276 u127 127),Z683,Z683⟩,⟨(R u100 Z1846 100),(R Z5811 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2744,Z7203,Z2744,Z2744⟩,Z3762⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5423 u93 93) u109 109),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u57 Z2093 57),(R Z6012 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),(R Z7479 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5081 u84 84),Z268,Z268⟩,⟨(R u28 Z1290 28),(R (R Z5605 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2354 62),Z6468,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,(R Z7792 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z5185 u84 84),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1579 u23 23),Z5736,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2581,(R Z6875 u104 104),Z2581,Z2581⟩,Z3595⟩,⟨⟨(R u7 Z725 7),Z5318,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1895,(R (R Z5833 u109 109) u117 117),Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z7262,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3823⟩,⟨⟨(R u28 Z984 28),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2159,Z6092,Z2159,Z2159⟩,⟨Z3018,Z7574,Z3018,Z3018⟩,(R (R Z4953 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5004 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1087,Z5497,Z1087,Z1087⟩,⟨Z2233,Z6212,Z2233,Z2233⟩,⟨(R Z3118 u116 116),(R Z7671 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5112 u84 84) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1358,Z1358⟩,⟨Z2407,Z6600,Z2407,Z2407⟩,⟨Z3415,(R (R Z7846 u104 104) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z594 76),(R Z5218 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u100 Z1739 100),Z5769,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2635,(R Z7022 u104 104),Z2635,Z2635⟩,Z3675⟩,⟨⟨(R u65 Z853 65),Z5363,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1957,(R Z5864 u117 117),Z1957,Z1957⟩,⟨Z2884,(R Z7348 u104 104),Z2884,Z2884⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5021 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u76 Z2272 76),Z6292,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z3198 126),(R Z7713 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5144 u84 84) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1409 28),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2463,(R (R Z6684 u104 104) u116 116),Z2463,Z2463⟩,Z3472⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R Z5243 u32 32) u96 96) u117 117),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1763,(R Z5791 u109 109),Z1763,Z1763⟩,⟨Z2679,(R Z7156 u116 116),Z2679,Z2679⟩,Z3735⟩,⟨⟨Z910,(R Z5399 u117 117),Z910,Z910⟩,⟨(R u7 Z1996 7),Z5956,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z7440,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z5058 u84 84),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R u87 Z1212 87),(R (R Z5580 u93 93) u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2299,Z6408,Z2299,Z2299⟩,⟨(R u126 Z3302 126),Z7772,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 Z1518 62),Z5715,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2509 57),Z6803,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3566⟩,⟨⟨Z702,(R Z5290 u109 109),Z702,Z702⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5816 u127 127),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u62 Z2780 62),(R Z7225 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3778⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5429 u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),Z6028,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),Z7485,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,(R (R Z5088 u84 84) u93 93),Z291,Z291⟩,⟨(R u28 Z1302 28),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2362 62),Z6484,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,Z7819,Z3351,Z3351⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u1 Z1668 1),(R Z5742 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2586,Z6906,Z2586,Z2586⟩,Z3610⟩,⟨⟨(R Z780 u12 12),Z5325,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5838,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2827,(R Z7276 u116 116),Z2827,Z2827⟩,Z3827⟩,⟨⟨Z989,Z5458,Z989,Z989⟩,⟨Z2183,Z6120,Z2183,Z2183⟩,⟨(R u57 Z3022 57),Z7602,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4959⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5008 u117 117),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1103,(R Z5503 u117 117),Z1103,Z1103⟩,⟨Z2239,Z6236,Z2239,Z2239⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7678 u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R (R (R Z5630 u32 32) u96 96) u109 109),Z1384,Z1384⟩,⟨Z2423,Z6628,Z2423,Z2423⟩,⟨Z3427,(R Z7851 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5224 u93 93),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1744,(R Z5773 u127 127),Z1744,Z1744⟩,⟨Z2659,(R Z7032 u116 116),Z2659,Z2659⟩,Z3691⟩,⟨⟨Z864,Z5373,Z864,Z864⟩,⟨(R Z1973 u104 104),(R Z5869 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2897,(R Z7381 u116 116),Z2897,Z2897⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5039,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5540 u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u100 Z2276 100),Z6316,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3203 126),Z7719,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5150 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1450,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1450,Z1450⟩,⟨(R Z2477 u64 64),Z6700,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3501⟩,⟨⟨Z663,Z5258,Z663,Z663⟩,⟨(R (R Z1788 u3 3) u36 36),Z5797,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2722,(R Z7168 u116 116),Z2722,Z2722⟩,Z3741⟩,⟨⟨(R Z914 u84 84),Z5409,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2052 u36 36),Z5972,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2946 57),Z7457,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z5069 u84 84) u117 117),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u57 Z1242 57),(R (R Z5585 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨Z3318,(R Z7782 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z481 76),(R Z5173 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1545 126),(R Z5726 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),(R Z6816 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3581⟩,⟨⟨(R u7 Z710 7),Z5301,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z5821 u109 109),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u62 Z2787 62),Z7239,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3786⟩,⟨⟨(R u28 Z975 28),(R (R Z5434 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2125 121),Z6056,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7499 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5093 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1331,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1331,Z1331⟩,⟨(R u62 Z2368 62),Z6508,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3357,(R Z7826 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z535,Z5193,Z535,Z535⟩,⟨(R u65 Z1692 65),(R Z5748 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z6946,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3632⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5338 u93 93),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1924,(R Z5846 u127 127),Z1924,Z1924⟩,⟨Z2836,(R Z7283 u104 104),Z2836,Z2836⟩,Z3831⟩,⟨⟨(R Z1044 u23 23),Z5470,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2188,Z6148,Z2188,Z2188⟩,⟨(R u57 Z3032 57),Z7622,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4974 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5013 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1119,Z1119⟩,⟨Z2243,Z6252,Z2243,Z2243⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7687 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u92 92),(R (R (R Z5634 u32 32) u96 96) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6645 u116 116),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3443⟩,⟨⟨Z620,(R (R Z5231 u93 93) u117 117),Z620,Z620⟩,⟨(R u100 Z1751 100),(R Z5779 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2665,(R Z7105 u116 116),Z2665,Z2665⟩,Z3710⟩,⟨⟨Z882,(R Z5381 u127 127),Z882,Z882⟩,⟨(R u7 Z1981 7),Z5890,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7390 u104 104) u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5046 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u76 Z2281 76),Z6348,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3209 126),(R Z7724 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5156 u84 84) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1461,(R (R Z5650 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2490,(R Z6712 u116 116),Z2490,Z2490⟩,Z3519⟩,⟨⟨Z679,Z5265,Z679,Z679⟩,⟨(R u100 Z1794 100),(R Z5806 u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2735,(R Z7186 u116 116),Z2735,Z2735⟩,Z3755⟩,⟨⟨Z926,(R (R Z5414 u117 117) u127 127),Z926,Z926⟩,⟨(R Z2056 u36 36),Z5988,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2952 121),Z7470,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5074 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5601 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2319,Z6448,Z2319,Z2319⟩,⟨Z3323,(R Z7788 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z485,(R Z5180 u84 84),Z485,Z485⟩,⟨Z1566,Z5732,Z1566,Z1566⟩,⟨Z2560,Z6852,Z2560,Z2560⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R Z5308 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1885,(R (R Z5828 u109 109) u117 117),Z1885,Z1885⟩,⟨(R u126 Z2809 126),(R Z7246 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3801⟩,⟨⟨(R u28 Z979 28),(R (R Z5438 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2140,Z6068,Z2140,Z2140⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7518,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4945⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5097 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1339,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1339,Z1339⟩,⟨(R u126 Z2391 126),(R Z6528 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,(R Z7833 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z576 76),(R Z5200 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1700 65),Z5755,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6967,Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z5852 u127 127),Z1928,Z1928⟩,⟨(R Z2848 u23 23),(R Z7288 u116 116),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3839⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5481 u109 109),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z7634,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4983 u32 32) u96 96) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4989 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1080,(R (R Z5487 u109 109) u127 127),Z1080,Z1080⟩,⟨Z2220,Z6192,Z2220,Z2220⟩,⟨(R u28 Z3081 28),Z7656,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1349 28),(R (R Z5623 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2403,(R Z6584 u104 104),Z2403,Z2403⟩,⟨Z3388,(R Z7842 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z587 76),Z5211,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1734 u36 36),(R (R Z5764 u109 109) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2631,Z6991,Z2631,Z2631⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R Z5349 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1949,(R Z5858 u117 117),Z1949,Z1949⟩,⟨Z2878,(R Z7330 u116 116),Z2878,Z2878⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5018,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1127,Z1127⟩,⟨Z2269,(R Z6276 u104 104),Z2269,Z2269⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7703 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1396 28),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2455,Z6672,Z2455,Z2455⟩,Z3469⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5240 u32 32) u96 96),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1756,(R (R Z5785 u117 117) u127 127),Z1756,Z1756⟩,⟨Z2673,(R Z7140 u104 104),Z2673,Z2673⟩,Z3722⟩,⟨⟨Z907,(R Z5390 u109 109),Z907,Z907⟩,⟨(R u7 Z1992 7),Z5930,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7419,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5054,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1205 u23 23),(R (R Z5576 u93 93) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6380,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R Z3233 u64 64),(R Z7730 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z472,(R Z5163 u84 84),Z472,Z472⟩,⟨(R u62 Z1507 62),Z5712,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2505 u104 104),Z6789,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3534⟩,⟨⟨Z689,(R Z5281 u117 117),Z689,Z689⟩,⟨(R u100 Z1848 100),(R (R Z5813 u117 117) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2772,Z7204,Z2772,Z2772⟩,Z3763⟩,⟨⟨(R u87 Z954 87),(R Z5425 u93 93),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u57 Z2095 57),Z6016,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4919 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5083 u84 84),Z269,Z269⟩,⟨(R u28 Z1291 28),(R (R Z5606 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2356 62),Z6472,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3335,Z7793,Z3335,Z3335⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5186 u84 84) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5737 u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2582,(R Z6879 u116 116),Z2582,Z2582⟩,Z3596⟩,⟨⟨Z758,Z5321,Z758,Z758⟩,⟨Z1897,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1897,Z1897⟩,⟨(R u126 Z2818 126),(R Z7263 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3824⟩,⟨⟨(R u28 Z985 28),Z5454,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2161,Z6100,Z2161,Z2161⟩,⟨(R u57 Z3019 57),Z7584,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5005,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5499 u117 117),Z1088,Z1088⟩,⟨Z2236,(R Z6216 u104 104),Z2236,Z2236⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7673 u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5113 u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1359,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1359,Z1359⟩,⟨Z2409,Z6604,Z2409,Z2409⟩,⟨Z3422,(R (R Z7848 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5219,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u100 Z1740 100),(R Z5770 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2637,(R Z7028 u104 104),Z2637,Z2637⟩,Z3677⟩,⟨⟨(R u65 Z854 65),Z5366,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1968,Z5866,Z1968,Z1968⟩,⟨Z2885,(R Z7351 u116 116),Z2885,Z2885⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5034 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u100 Z2273 100),Z6300,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3199 126),(R Z7716 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5145 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2465,(R Z6688 u104 104),Z2465,Z2465⟩,Z3495⟩,⟨⟨Z652,(R (R Z5244 u32 32) u96 96),Z652,Z652⟩,⟨Z1765,(R Z5793 u109 109),Z1765,Z1765⟩,⟨Z2681,(R Z7163 u104 104),Z2681,Z2681⟩,Z3737⟩,⟨⟨(R Z911 u84 84),(R Z5402 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),(R Z7442 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R (R Z5059 u84 84) u93 93),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5581 u93 93) u117 117),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨Z2304,Z6416,Z2304,Z2304⟩,⟨(R u126 Z3304 126),(R Z7777 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z5169 u84 84) u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 Z1519 62),(R Z5716 u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2512 57),Z6807,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3568⟩,⟨⟨Z703,(R Z5297 u127 127),Z703,Z703⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5818 u109 109),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u62 Z2781 62),Z7227,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3780⟩,⟨⟨(R u28 Z972 28),(R (R Z5430 u93 93) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2117 121),Z6036,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z7488 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4931⟩⟩,⟨⟨⟨Z292,(R (R (R Z5089 u32 32) u84 84) u96 96),Z292,Z292⟩,⟨Z1313,(R (R Z5610 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u62 Z2364 62),(R Z6488 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3352,(R Z7821 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z522 76),(R Z5190 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1672 1),(R Z5743 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,(R Z6915 u116 116),Z2596,Z2596⟩,Z3611⟩,⟨⟨(R Z782 u32 32),(R Z5326 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z5840,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z2828,(R Z7278 u104 104),Z2828,Z2828⟩,Z3828⟩,⟨⟨(R u28 Z990 28),Z5461,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2185,Z6124,Z2185,Z2185⟩,⟨(R u57 Z3029 57),(R Z7603 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5009,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z5505 u117 117) u127 127),Z1108,Z1108⟩,⟨Z2240,Z6240,Z2240,Z2240⟩,⟨Z3124,(R (R Z7680 u104 104) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z1385,Z1385⟩,⟨Z2425,Z6632,Z2425,Z2425⟩,⟨Z3428,(R Z7852 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z599,(R Z5226 u93 93),Z599,Z599⟩,⟨Z1746,(R Z5775 u117 117),Z1746,Z1746⟩,⟨(R Z2660 u116 116),(R Z7036 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3696⟩,⟨⟨Z875,Z5375,Z875,Z875⟩,⟨(R Z1974 u104 104),(R (R Z5871 u117 117) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2899 u64 64),(R Z7383 u104 104),(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5040,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5549 u93 93),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6328,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z3206 126),(R Z7721 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z5151 u84 84),Z436,Z436⟩,⟨Z1455,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1455,Z1455⟩,⟨(R Z2478 u64 64),(R Z6704 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3503⟩,⟨⟨Z667,Z5262,Z667,Z667⟩,⟨(R (R Z1790 u3 3) u36 36),Z5799,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2725,(R Z7172 u116 116),Z2725,Z2725⟩,Z3752⟩,⟨⟨(R Z916 u84 84),(R Z5411 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z2053 u36 36),Z5976,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2947 57),Z7458,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5070 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5598 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R Z6432 u104 104),Z2313,Z2313⟩,⟨Z3319,Z7783,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z5177 u84 84) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 Z1546 126),(R Z5727 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6825,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3583⟩,⟨⟨(R u7 Z713 7),(R Z5303 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5824 u109 109) u117 117),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u62 Z2789 62),(R Z7243 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3787⟩,⟨⟨Z976,(R (R (R Z5435 u32 32) u96 96) u109 109),Z976,Z976⟩,⟨(R Z2131 u109 109),Z6057,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7503,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4941⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5094 u84 84) u109 109),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1336 u92 92),(R (R Z5614 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u126 Z2386 126),Z6512,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z7828 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5194 u93 93),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u65 Z1694 65),Z5750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z6948,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3633⟩,⟨⟨Z811,(R (R Z5341 u32 32) u96 96),Z811,Z811⟩,⟨Z1925,(R (R Z5849 u117 117) u127 127),Z1925,Z1925⟩,⟨Z2837,(R Z7284 u104 104),Z2837,Z2837⟩,Z3833⟩,⟨⟨(R Z1046 u23 23),(R Z5472 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2189,(R Z6152 u104 104),Z2189,Z2189⟩,⟨(R u121 Z3046 121),(R Z7623 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4980 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5014,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1123,Z1123⟩,⟨Z2245,Z6260,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7697,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u92 92),(R (R Z5635 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6652,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3445⟩,⟨⟨Z621,(R (R Z5236 u32 32) u96 96),Z621,Z621⟩,⟨(R u100 Z1752 100),Z5781,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2667,(R Z7116 u116 116),Z2667,Z2667⟩,Z3713⟩,⟨⟨Z885,(R Z5382 u109 109),Z885,Z885⟩,⟨(R u7 Z1984 7),Z5898,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2926 u116 116),(R Z7393 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5047 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z5563 u93 93) u109 109),Z1182,Z1182⟩,⟨(R u100 Z2282 100),Z6352,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3210 126),(R (R Z7725 u104 104) u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5158 u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1469,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1469,Z1469⟩,⟨(R Z2501 u104 104),Z6725,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3522⟩,⟨⟨Z680,Z5266,Z680,Z680⟩,⟨(R u100 Z1799 100),(R Z5807 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2738,Z7193,Z2738,Z2738⟩,Z3756⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5417 u127 127),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u121 Z2954 121),(R Z7472 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4911 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5075 u32 32) u84 84) u96 96),Z247,Z247⟩,⟨(R u121 Z1276 121),(R (R Z5602 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6452,Z2320,Z2320⟩,⟨Z3324,(R (R Z7789 u104 104) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z486,(R Z5181 u84 84),Z486,Z486⟩,⟨Z1569,Z5733,Z1569,Z1569⟩,⟨Z2561,(R Z6854 u116 116),Z2561,Z2561⟩,Z3591⟩,⟨⟨(R u7 Z720 7),Z5310,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1888,(R Z5829 u109 109),Z1888,Z1888⟩,⟨(R u126 Z2812 126),Z7247,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3803⟩,⟨⟨Z980,(R (R (R Z5439 u32 32) u96 96) u117 117),Z980,Z980⟩,⟨Z2151,Z6076,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7520 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4946⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5098 u84 84) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1340 u92 92),(R (R Z5618 u32 32) u96 96),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u126 Z2393 126),Z6529,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,(R (R Z7835 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z577 76),(R Z5204 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1701 65),Z5756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6980 u116 116),Z2619,Z2619⟩,Z3645⟩,⟨⟨(R u1 Z828 1),(R (R Z5345 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1931,Z5854,Z1931,Z1931⟩,⟨(R Z2849 u23 23),Z7289,(R Z2849 u23 23),(R Z2849 u23 23)⟩,Z3840⟩,⟨⟨Z1076,(R Z5482 u109 109),Z1076,Z1076⟩,⟨Z2207,Z6176,Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z7639,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4984 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1081,Z5488,Z1081,Z1081⟩,⟨Z2222,Z6200,Z2222,Z2222⟩,⟨(R u28 Z3091 28),Z7659,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5110 u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1350 28),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2404,Z6592,Z2404,Z2404⟩,⟨Z3390,(R (R Z7844 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z590 76),Z5212,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1735 u36 36),(R Z5766 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,Z7005,Z2632,Z2632⟩,Z3666⟩,⟨⟨(R u65 Z847 65),(R (R Z5350 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1950,Z5860,Z1950,Z1950⟩,⟨Z2879,Z7337,Z2879,Z2879⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5019,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1128,Z1128⟩,⟨(R u100 Z2270 100),Z6284,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3195 126),Z7704,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5138 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1398 28),(R (R Z5640 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2459,(R Z6677 u104 104),Z2459,Z2459⟩,Z3470⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z5241 u32 32) u96 96),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1757,Z5786,Z1757,Z1757⟩,⟨Z2675,(R Z7143 u116 116),Z2675,Z2675⟩,Z3732⟩,⟨⟨Z908,(R (R Z5393 u109 109) u117 117),Z908,Z908⟩,⟨(R u7 Z1993 7),Z5942,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2938 57),(R Z7421 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3884⟩⟩,⟨⟨⟨Z87,(R Z5055 u127 127),Z87,Z87⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5577 u93 93) u117 117),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u76 Z2287 76),Z6400,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3234 u64 64),Z7731,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z473,(R (R Z5164 u84 84) u127 127),Z473,Z473⟩,⟨(R u62 Z1509 62),(R Z5713 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2506 u104 104),Z6793,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3545⟩,⟨⟨Z692,(R Z5287 u109 109),Z692,Z692⟩,⟨(R u100 Z1853 100),Z5814,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2774 62),Z7223,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3775⟩,⟨⟨Z958,(R Z5426 u93 93),Z958,Z958⟩,⟨(R u57 Z2099 57),Z6020,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2959 121),(R Z7482 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5085 u84 84),Z270,Z270⟩,⟨(R u28 Z1299 28),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2358 62),(R Z6476 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,(R Z7796 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5187 u84 84) u117 117),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1659,Z5740,Z1659,Z1659⟩,⟨Z2584,Z6903,Z2584,Z2584⟩,Z3608⟩,⟨⟨Z773,Z5322,Z773,Z773⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R Z5836 u109 109) u127 127),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨Z2825,(R Z7273 u104 104),Z2825,Z2825⟩,Z3825⟩,⟨⟨(R u28 Z987 28),(R Z5456 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2162,Z6104,Z2162,Z2162⟩,⟨(R u57 Z3020 57),(R Z7586 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5006,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1098,Z5500,Z1098,Z1098⟩,⟨Z2237,Z6224,Z2237,Z2237⟩,⟨(R Z3120 u92 92),Z7674,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1367,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z1367,Z1367⟩,⟨Z2413,(R Z6612 u104 104),Z2413,Z2413⟩,⟨Z3424,(R Z7849 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5221 u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u100 Z1741 100),Z5771,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,(R (R Z7029 u104 104) u116 116),Z2655,Z2655⟩,Z3689⟩,⟨⟨(R u65 Z856 65),(R Z5369 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1971 u104 104),(R Z5867 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2888,Z7352,Z2888,Z2888⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5036,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5534 u93 93) u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2274,Z6304,Z2274,Z2274⟩,⟨(R u126 Z3201 126),Z7717,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5146 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R (R Z5644 u32 32) u96 96),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2472,(R Z6695 u116 116),Z2472,Z2472⟩,Z3498⟩,⟨⟨Z653,(R (R Z5245 u32 32) u96 96),Z653,Z653⟩,⟨Z1779,(R Z5794 u109 109),Z1779,Z1779⟩,⟨Z2684,(R (R Z7165 u104 104) u116 116),Z2684,Z2684⟩,Z3738⟩,⟨⟨(R Z912 u84 84),(R Z5404 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2038,Z5964,Z2038,Z2038⟩,⟨(R u57 Z2943 57),Z7443,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4603⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R (R Z5060 u32 32) u84 84) u96 96),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1235,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1235,Z1235⟩,⟨Z2306,Z6420,Z2306,Z2306⟩,⟨(R (R Z3315 u96 96) u127 127),Z7778,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5170 u84 84) u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 Z1520 62),Z5723,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2518 57),Z6809,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3570⟩,⟨⟨Z704,(R Z5299 u117 117),Z704,Z704⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5819 u109 109) u117 117),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u62 Z2783 62),(R Z7233 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3782⟩,⟨⟨Z973,(R (R Z5432 u32 32) u96 96),Z973,Z973⟩,⟨(R u121 Z2119 121),Z6048,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z7490,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4932⟩⟩,⟨⟨⟨Z293,(R Z5091 u84 84),Z293,Z293⟩,⟨Z1319,(R (R Z5611 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u62 Z2365 62),Z6492,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,Z7822,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5191 u84 84) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1677 1),Z5745,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2605,Z6920,Z2605,Z2605⟩,Z3613⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5327 u32 32) u93 93) u96 96),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z5841,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨Z2830,Z7279,Z2830,Z2830⟩,Z3829⟩,⟨⟨Z1023,Z5466,Z1023,Z1023⟩,⟨Z2186,Z6128,Z2186,Z2186⟩,⟨(R u57 Z3030 57),Z7612,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4966 u32 32) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5010,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,(R Z5507 u127 127),Z1113,Z1113⟩,⟨Z2241,Z6244,Z2241,Z2241⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7683 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z387,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z387,Z387⟩,⟨Z1387,(R (R Z5632 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2427,(R Z6636 u104 104),Z2427,Z2427⟩,Z3430⟩,⟨⟨Z609,(R (R Z5227 u93 93) u109 109),Z609,Z609⟩,⟨(R u100 Z1749 100),Z5777,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2661 u116 116),(R Z7048 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3707⟩,⟨⟨Z877,Z5379,Z877,Z877⟩,⟨Z1975,(R Z5872 u127 127),Z1975,Z1975⟩,⟨(R Z2900 u64 64),(R Z7388 u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5041 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5559 u93 93) u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2278 76),(R Z6332 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3207 126),Z7722,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R Z5153 u84 84) u117 117),Z440,Z440⟩,⟨Z1458,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1458,Z1458⟩,⟨(R Z2480 u64 64),Z6705,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3505⟩,⟨⟨Z675,Z5263,Z675,Z675⟩,⟨(R Z1791 u3 3),Z5800,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2729,Z7173,Z2729,Z2729⟩,Z3753⟩,⟨⟨Z917,(R Z5412 u117 117),Z917,Z917⟩,⟨Z2054,Z5980,Z2054,Z2054⟩,⟨(R u57 Z2948 57),(R Z7459 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2316,Z6440,Z2316,Z2316⟩,⟨Z3320,(R Z7785 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z483,(R Z5178 u84 84),Z483,Z483⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5730 u109 109),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u121 Z2547 121),Z6835,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3585⟩,⟨⟨(R u7 Z714 7),Z5305,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R Z5826 u109 109),Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z7244,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3789⟩,⟨⟨Z977,(R (R Z5436 u32 32) u96 96),Z977,Z977⟩,⟨Z2136,Z6059,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7510 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4942⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5095 u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1337 u92 92),(R (R Z5615 u32 32) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u126 Z2388 126),(R Z6516 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7829,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5195 u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1695 65),(R Z5753 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6950,Z2611,Z2611⟩,Z3635⟩,⟨⟨(R u1 Z814 1),(R (R Z5342 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1926,Z5850,Z1926,Z1926⟩,⟨Z2839,(R (R Z7285 u104 104) u116 116),Z2839,Z2839⟩,Z3835⟩,⟨⟨(R Z1047 u23 23),Z5476,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2190,Z6160,Z2190,Z2190⟩,⟨(R u121 Z3047 121),(R Z7628 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4981 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5015,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1124,Z1124⟩,⟨Z2248,Z6264,Z2248,Z2248⟩,⟨(R u62 Z3191 62),(R Z7700 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1391 u92 92),(R (R Z5636 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z6656 u104 104),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3446⟩,⟨⟨Z623,(R (R Z5237 u32 32) u96 96),Z623,Z623⟩,⟨(R u100 Z1753 100),(R Z5782 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2668,Z7119,Z2668,Z2668⟩,Z3715⟩,⟨⟨Z895,Z5383,Z895,Z895⟩,⟨(R u7 Z1986 7),Z5906,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7394,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5049,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1195,Z1195⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6356,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3229,(R Z7726 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z467 76),(R Z5159 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1470,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1470,Z1470⟩,⟨(R Z2502 u104 104),(R Z6726 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3524⟩,⟨⟨Z681,(R Z5273 u117 117),Z681,Z681⟩,⟨Z1805,Z5809,Z1805,Z1805⟩,⟨Z2740,Z7198,Z2740,Z2740⟩,Z3759⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R (R Z5418 u32 32) u93 93) u96 96),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u57 Z2086 57),Z6004,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z7474 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z259,(R Z5077 u84 84),Z259,Z259⟩,⟨(R u121 Z1277 121),(R (R Z5603 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,⟨Z3326,(R Z7790 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z491,(R (R Z5182 u84 84) u127 127),Z491,Z491⟩,⟨(R (R Z1574 u23 23) u32 32),(R Z5734 u117 117),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2572,Z6860,Z2572,Z2572⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R (R Z5314 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1893,(R (R Z5831 u109 109) u127 127),Z1893,Z1893⟩,⟨(R u126 Z2813 126),(R Z7260 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3805⟩,⟨⟨(R u28 Z981 28),(R (R Z5440 u32 32) u96 96),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2154,Z6080,Z2154,Z2154⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7535,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4949⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5100 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R (R Z5619 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z6532,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R Z7836 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z579 76),Z5205,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1703 65),Z5758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6983,Z2620,Z2620⟩,Z3647⟩,⟨⟨(R u1 Z830 1),(R (R Z5346 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1936,Z5855,Z1936,Z1936⟩,⟨(R Z2850 u23 23),(R Z7292 u116 116),(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3854⟩,⟨⟨Z1077,(R Z5483 u109 109),Z1077,Z1077⟩,⟨Z2210,Z6180,Z2210,Z2210⟩,⟨(R u121 Z3060 121),(R Z7641 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4985 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27778 ok27778)
