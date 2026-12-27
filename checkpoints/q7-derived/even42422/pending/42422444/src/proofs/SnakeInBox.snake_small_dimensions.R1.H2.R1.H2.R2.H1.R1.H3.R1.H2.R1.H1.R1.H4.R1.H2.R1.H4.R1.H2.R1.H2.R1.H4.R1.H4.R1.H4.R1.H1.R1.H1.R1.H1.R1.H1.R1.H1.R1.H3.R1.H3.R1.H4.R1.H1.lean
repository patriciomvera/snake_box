import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s12907 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 1663171) (lf 16577847519) (lf 118759604838488)) (node (lf 10604437650) (lf 6107603027) (lf 3490135) (lf 10604437650)) (node (lf 10625756950164884652048) (lf 123710025195727) (lf 125355869110316) (lf 10625756950164884652048)) (node (lf 16040583343) (lf 1941613) (lf 8634103149472806371386) (lf 16040583343))) (node (node (lf 145136608681988) (lf 6912811079) (lf 3547567) (lf 1044936278552674324)) (node (lf 10404368998033204142098) (lf 1777753) (lf 3391851) (lf 10404368998033204142098)) (node (lf 11476967587) (lf 9445746397716005126304) (lf 1638472) (lf 11476967587)) (node (lf 20804255766) (lf 1076488969238724782) (lf 8412670170690432434248) (lf 20804255766))) (node (node (lf 1433759) (lf 14698504387) (lf 3260709) (lf 1433759)) (node (lf 15944730714125) (lf 16711950553) (lf 3219847) (lf 15944730714125)) (node (lf 1400875) (lf 1603340847951945826) (lf 8265006130714777223212) (lf 1400875)) (node (lf 12953559227) (lf 2040053) (lf 126458065109076) (lf 12953559227))) (node (node (lf 10134659219) (lf 14966989007) (lf 3391803) (lf 10134659219)) (node (lf 2214846487) (lf 6510321749) (lf 8412553052910864777244) (lf 2214846487)) (node (lf 59926403915789) (lf 136904835899593) (lf 119858310889516) (lf 59926403915789)) (node (lf 12819325103) (lf 1007675) (lf 128657893703776) (lf 12819325103)))) (node (node (node (lf 1597587) (lf 14161600707) (lf 140753999085790) (lf 114361557975048)) (node (lf 14564139157) (lf 14295916691) (lf 3490139) (lf 14564139157)) (node (lf 12953329821) (lf 14967070927) (lf 136350985551916) (lf 12953329821)) (node (lf 106114751766673) (lf 15906726117) (lf 8265096213702441074752) (lf 106114751766673))) (node (node (lf 1206988890464952324) (lf 126457663250626) (lf 3162383) (lf 1044936279357980704)) (node (lf 120407060603027) (lf 6510288969) (lf 3391859) (lf 120407060603027)) (node (lf 8338730055520019054755) (lf 7181475939) (lf 1785946) (lf 8338730055520019054755)) (node (lf 1414197357364863018) (lf 203417839222866) (lf 123158724870216) (lf 1414197357364863018))) (node (node (lf 2214731789) (lf 1712331) (lf 3178801) (lf 2214731789)) (node (lf 10478164982626875818004) (lf 104576584825608357357961290) (lf 3441021) (lf 10478164982626875818004)) (node (lf 102815948431523) (lf 9003074085041039229092) (lf 7822320301741961707564) (lf 102815948431523)) (node (lf 12953559197) (lf 16712130791) (lf 8412724223781565628506) (lf 12953559197))) (node (node (lf 10403111059) (lf 16040714443) (lf 3408193) (lf 10403111059)) (node (lf 10805829787) (lf 15101305051) (lf 8412670146501176623132) (lf 10805829787)) (node (lf 8707709976289488437388) (lf 136355080093896) (lf 8634103141776224976940) (lf 8707709976289488437388)) (node (lf 175926223028272) (lf 208915397443676) (lf 136354743648356) (lf 175926223028272)))) (node (node (node (lf 2483101701) (lf 1745097) (lf 2105593) (lf 828743704692031500)) (node (lf 972878685320429716) (lf 51132995624981) (lf 3440993) (lf 972878685320429716)) (node (lf 123708011454621) (lf 12986944728738600517664) (lf 1523770) (lf 123708011454621)) (node (lf 12550824083) (lf 15906676909) (lf 8412724209487914467392) (lf 12550824083))) (node (node (lf 11611021453) (lf 57729259986953) (lf 3244315) (lf 1044939579503476798)) (node (lf 837756402579759250) (lf 66526963769429) (lf 3252619) (lf 837756402579759250)) (node (lf 10773348923200854310916) (lf 15369789603) (lf 1867876) (lf 10773348923200854310916)) (node (lf 105015911276715) (lf 2007219) (lf 119860995244116) (lf 105015911276715))) (node (node (lf 10805715085) (lf 1663117) (lf 3424565) (lf 10805715085)) (node (lf 103914386186389) (lf 122610245001371) (lf 3383707) (lf 103914386186389)) (node (lf 837765199746654370) (lf 9076870067985174806694) (lf 8043735273822407524396) (lf 837765199746654370)) (node (lf 4362592315) (lf 25233924200) (lf 8634103167064992415834) (lf 4362592315))) (node (node (lf 5704491029) (lf 53331750363153) (lf 3547567) (lf 5704491029)) (node (lf 10671579287) (lf 15101305045) (lf 8634103132980131954716) (lf 10671579287)) (node (lf 11879702699) (lf 59930565173291) (lf 9150638997438796218412) (lf 11879702699)) (node (lf 106115691323553) (lf 2105533) (lf 1103500665357533196) (lf 106115691323553)))) (node (node (node (lf 1155205) (lf 1745029) (lf 17249018049) (lf 1044936278015803404)) (node (lf 1269787) (lf 1531274456545771540) (lf 3424613) (lf 1269787)) (node (lf 8265006124671624773776) (lf 141302345441489) (lf 125357211287616) (lf 8265006124671624773776)) (node (lf 20669825044) (lf 16040943823) (lf 128655746220096) (lf 20669825044))) (node (node (lf 1216014783430770704) (lf 1663051) (lf 3522845) (lf 1044949475108126800)) (node (lf 1286173) (lf 15101272277) (lf 3449251) (lf 1286173)) (node (lf 125355869642884) (lf 15772442787) (lf 7822257251347178405932) (lf 125355869642884)) (node (lf 855787295844221082) (lf 1859795) (lf 123159530176596) (lf 855787295844221082))) (node (node (lf 936845490254913676) (lf 15906513037) (lf 3359031) (lf 936845490254913676)) (node (lf 8117414157133615939724) (lf 990912328639266970) (lf 1277980) (lf 8117414157133615939724)) (node (lf 26941055131685) (lf 66527500755017) (lf 116559775957036) (lf 26941055131685)) (node (lf 106115691405471) (lf 9445854497302812229816) (lf 9150639022727563657306) (lf 106115691405471))) (node (node (lf 10537312389) (lf 15101206673) (lf 3490133) (lf 10537312389)) (node (lf 14966841503) (lf 14832803997) (lf 136349911810076) (lf 14966841503)) (node (lf 12819226795) (lf 1071986469458690250) (lf 8634058113476532584506) (lf 12819226795)) (node (lf 9445602264933595545760) (lf 17249001695) (lf 1103500666699710496) (lf 9445602264933595545760))))) (node (node (node (node (lf 1204357) (lf 1728707) (lf 16577847487) (lf 134705745166440)) (node (lf 12416376981) (lf 745555) (lf 3359067) (lf 12416376981)) (node (lf 123705863954589) (lf 15101321435) (lf 126455380754476) (lf 123705863954589)) (node (lf 1450033) (lf 7315742821) (lf 125356808634426) (lf 1450033))) (node (node (lf 1188989885118226436) (lf 127007486189767) (lf 3227913) (lf 972878684648833046)) (node (lf 102815008792731) (lf 6510288981) (lf 3285391) (lf 102815008792731)) (node (lf 11476983971) (lf 9445746396616225063072) (lf 123159530176596) (lf 11476983971)) (node (lf 16711688377) (lf 1007715) (lf 8634031099575349706824) (lf 16711688377))) (node (node (lf 1695919) (lf 15772246211) (lf 3195179) (lf 1695919)) (node (lf 51129237069845) (lf 16711885001) (lf 3375485) (lf 51129237069845)) (node (lf 58827831877675) (lf 13134568226422340206628) (lf 8412580083304722071596) (lf 58827831877675)) (node (lf 12685107373) (lf 2007269) (lf 128657088397396) (lf 12685107373))) (node (node (lf 10403094675) (lf 16040730831) (lf 3440955) (lf 10403094675)) (node (lf 4228128799) (lf 6510321693) (lf 102265050841116) (lf 4228128799)) (node (lf 11068532857727317475340) (lf 1117020816129425608) (lf 9150566939844758159404) (lf 11068532857727317475340)) (node (lf 12819325087) (lf 1007725) (lf 9150639026026098540640) (lf 12819325087)))) (node (node (node (lf 1597603) (lf 15235342531) (lf 140753999085758) (lf 118759604551688)) (node (lf 14564139169) (lf 14698569875) (lf 3178845) (lf 14564139169)) (node (lf 15100813469) (lf 14967070879) (lf 116560715481146) (lf 15100813469)) (node (lf 97318457409680) (lf 1941739) (lf 8412670166292385923136) (lf 97318457409680))) (node (node (lf 1206988891270258692) (lf 1646665) (lf 3227925) (lf 8560262115688654241824)) (node (lf 120409073885339) (lf 8120967257) (lf 3424627) (lf 120409073885339)) (node (lf 1351717) (lf 7181492323) (lf 125359358771296) (lf 1351717)) (node (lf 1414197357364863002) (lf 2023669) (lf 9150593976835685220424) (lf 1414197357364863002))) (node (node (lf 3288473613) (lf 14832771275) (lf 3211569) (lf 3288473613)) (node (lf 10478164982626875768844) (lf 104576584825608357357961242) (lf 3473789) (lf 10478164982626875768844)) (node (lf 129205167038635) (lf 131407277777063) (lf 8633977040986658373676) (lf 129205167038635)) (node (lf 12684992669) (lf 2023655) (lf 8634085152666482901082) (lf 12684992669))) (node (node (lf 14161207443) (lf 16040714439) (lf 3440961) (lf 14161207443)) (node (lf 10805829783) (lf 14832853205) (lf 119857237147676) (lf 10805829783)) (node (lf 3288719403) (lf 136355080077512) (lf 125355869110316) (lf 3288719403)) (node (lf 175926223028256) (lf 2105589) (lf 136355146301546) (lf 175926223028256)))) (node (node (node (lf 1409392645) (lf 1876169) (lf 2105569) (lf 828747003226963980)) (node (lf 118759605059732) (lf 51133264076821) (lf 3490145) (lf 118759605059732)) (node (lf 15100813457) (lf 12986944727638820388896) (lf 116561118134336) (lf 15100813457)) (node (lf 102266595197074) (lf 1941677) (lf 123158187999296) (lf 102266595197074))) (node (node (lf 10537246853) (lf 57729796874249) (lf 3277083) (lf 936857586492899398)) (node (lf 981871590655615122) (lf 66526426865737) (lf 3375481) (lf 981871590655615122)) (node (lf 94569074278532) (lf 15772475619) (lf 1884262) (lf 94569074278532)) (node (lf 105015911276699) (lf 2023651) (lf 9150566961834990714964) (lf 105015911276699))) (node (node (lf 11879587985) (lf 15906463885) (lf 3473717) (lf 11879587985)) (node (lf 6936696433977169445004) (lf 999920078253867210) (lf 116558702215196) (lf 6936696433977169445004)) (node (lf 1053937981860438178) (lf 1908841) (lf 8265096202707324796972) (lf 1053937981860438178)) (node (lf 4362592303) (lf 25233924184) (lf 125358956118106) (lf 4362592303))) (node (node (lf 10182981046450943836164) (lf 15101206735) (lf 3375445) (lf 10182981046450943836164)) (node (lf 12819095707) (lf 1843421) (lf 125354795368476) (lf 12819095707)) (node (lf 12819243183) (lf 109412288176133265261412394) (lf 136350985551916) (lf 12819243183)) (node (lf 106115557171377) (lf 2007277) (lf 1103509461987557396) (lf 106115557171377)))) (node (node (node (lf 11074183301) (lf 1876101) (lf 17248821441) (lf 8560262104693537964044)) (node (lf 50029859676187) (lf 9003002018649834406036) (lf 3457381) (lf 50029859676187)) (node (lf 2885984291) (lf 123709622460577) (lf 126456722931776) (lf 2885984291)) (node (lf 20669825044) (lf 16040943791) (lf 9150639008433912496192) (lf 20669825044))) (node (node (lf 1302673) (lf 13893198019) (lf 3211553) (lf 999917876880851032)) (node (lf 18143888236565) (lf 16711885013) (lf 3506553) (lf 18143888236565)) (node (lf 1368103) (lf 8634112179769926238370) (lf 8264979109117012951084) (lf 1368103)) (node (lf 855787295844155546) (lf 1859763) (lf 9150593983432754987092) (lf 855787295844155546))) (node (node (lf 1543675923) (lf 1941645) (lf 3408183) (lf 1543675923)) (node (lf 8117414155484147122316) (lf 6510321755) (lf 8412490002516081475612) (lf 8117414155484147122316)) (node (lf 26941055082509) (lf 66527500738633) (lf 9150539918246993887276) (lf 26941055082509)) (node (lf 12953575611) (lf 9445854496202495295672) (lf 136354072559706) (lf 12953575611))) (node (node (lf 14295474325) (lf 123709085524113) (lf 3539285) (lf 14295474325)) (node (lf 1318945) (lf 1810589) (lf 102266124582956) (lf 1318945)) (node (lf 16040452267) (lf 1071986469458690218) (lf 119859250413626) (lf 16040452267)) (node (lf 9445602264933595480224) (lf 17249001663) (lf 1103509462792863776) (lf 9445602264933595480224))))) (node (node (node (node (lf 1335429) (lf 1859779) (lf 16577716415) (lf 127555697860712)) (node (lf 12416458903) (lf 14698586323) (lf 3391835) (lf 12416458903)) (node (lf 15100813471) (lf 15101321423) (lf 128654404042796) (lf 15100813471)) (node (lf 1369121227842879504) (lf 7315742765) (lf 126456320278586) (lf 1369121227842879504))) (node (node (lf 1155085) (lf 113263121064130) (lf 3195149) (lf 1044936278686892054)) (node (lf 120407194837147) (lf 5973385289) (lf 3482023) (lf 120407194837147)) (node (lf 12013887651) (lf 1859683) (lf 128657088397396) (lf 12013887651)) (node (lf 16644571321) (lf 1007699) (lf 116561655005256) (lf 16644571321))) (node (node (lf 113261375897744) (lf 15772377291) (lf 3260715) (lf 113261375897744)) (node (lf 18143888187405) (lf 1117015867454554312) (lf 3391869) (lf 18143888187405)) (node (lf 10994736874783114616866) (lf 1603340847750594596) (lf 8633941012189639344172) (lf 10994736874783114616866)) (node (lf 12685107357) (lf 2007253) (lf 9150639019429028773972) (lf 12685107357))) (node (node (lf 12013707411) (lf 13893198023) (lf 3506491) (lf 12013707411)) (node (lf 2080595991) (lf 6241820701) (lf 105563585773596) (lf 2080595991)) (node (lf 8707709976289488486540) (lf 136355080093924) (lf 8634085127377715462188) (lf 8707709976289488486540)) (node (lf 864796144299262110) (lf 1007709) (lf 136354475212896) (lf 864796144299262110)))) (node (node (node (lf 106663500726404) (lf 1745091) (lf 140753998954686) (lf 127555697704968)) (node (lf 101165808402580) (lf 981901281160872082) (lf 3375457) (lf 101165808402580)) (node (lf 106113677893777) (lf 1008928926708908190) (lf 125356808634426) (lf 106113677893777)) (node (lf 105564995960976) (lf 15906726061) (lf 116561118134336) (lf 105564995960976))) (node (node (lf 95118293082253) (lf 57729796874311) (lf 3277077) (lf 1044936279626416164)) (node (lf 120409073901723) (lf 8120901705) (lf 3506547) (lf 120409073901723)) (node (lf 6778298403) (lf 15504023779) (lf 1835104) (lf 6778298403)) (node (lf 1414197357163397146) (lf 2007267) (lf 128656283091016) (lf 1414197357163397146))) (node (node (lf 2214731785) (lf 15906513099) (lf 3375413) (lf 2214731785)) (node (lf 88521223397525) (lf 104576584816600607743361050) (lf 3506557) (lf 88521223397525)) (node (lf 102816082649251) (lf 9076870068535266394310) (lf 109962706092076) (lf 102816082649251)) (node (lf 864795044787617948) (lf 2039929) (lf 123159932829786) (lf 864795044787617948))) (node (node (lf 14161240211) (lf 16040845519) (lf 3506497) (lf 14161240211)) (node (lf 12819112095) (lf 1810651) (lf 8412724189696705167388) (lf 12819112095)) (node (lf 4228259887) (lf 1925227) (lf 126455380754476) (lf 4228259887)) (node (lf 175926222913568) (lf 2105581) (lf 134704670638088) (lf 175926222913568)))) (node (node (node (lf 2483134469) (lf 15369674953) (lf 2105537) (lf 828750301761896460)) (node (lf 118759605141654) (lf 1531274456747122770) (lf 3514795) (lf 118759605141654)) (node (lf 15101075617) (lf 123710025179345) (lf 119859653066816) (lf 15101075617)) (node (lf 2523172) (lf 1957999) (lf 125357211287616) (lf 2523172))) (node (node (lf 11610988677) (lf 128107668906183) (lf 3440925) (lf 972886383511928902)) (node (lf 981886983952629915) (lf 66526963769417) (lf 3408249) (lf 981886983952629915)) (node (lf 125355869642914) (lf 15504007331) (lf 1917034) (lf 125355869642914)) (node (lf 105015911211163) (lf 2023635) (lf 8412724220483030745172) (lf 105015911211163))) (node (node (lf 14027071633) (lf 1941713) (lf 3506485) (lf 14027071633)) (node (lf 8117288054694580748428) (lf 999920078253867162) (lf 123155772080156) (lf 8117288054694580748428)) (node (lf 1053944579064422562) (lf 66527500755045) (lf 8412670155297269645356) (lf 1053944579064422562)) (node (lf 4362592287) (lf 206716307046488) (lf 126458467762266) (lf 4362592287))) (node (node (lf 10537312403) (lf 123709085573321) (lf 3391829) (lf 10537312403)) (node (lf 14966579355) (lf 15101304989) (lf 126454307012636) (lf 14966579355)) (node (lf 16040468655) (lf 131407411962059) (lf 105565599039546) (lf 16040468655)) (node (lf 141300197695665) (lf 1810621) (lf 1103500666028621846) (lf 141300197695665)))) (node (node (node (lf 1220741) (lf 1026937276696379524) (lf 3260675) (lf 828747003763834900)) (node (lf 50031738724379) (lf 6375923735) (lf 3506533) (lf 50031738724379)) (node (lf 6644080675) (lf 9445746397716005191888) (lf 128655746220096) (lf 6644080675)) (node (lf 4228177943) (lf 16040911055) (lf 8043735289215570313288) (lf 4228177943))) (node (node (lf 1433745) (lf 14698537163) (lf 3244321) (lf 8560262132181328658494)) (node (lf 18143888236557) (lf 136904298930377) (lf 3539321) (lf 18143888236557)) (node (lf 11678310562) (lf 1876069) (lf 102266124582956) (lf 11678310562)) (node (lf 846779546229620890) (lf 1728691) (lf 8634103163766457532500) (lf 846779546229620890))) (node (node (lf 1812111379) (lf 1062970472298791052) (lf 3522871) (lf 1812111379)) (node (lf 8117414157133615890572) (lf 6241869909) (lf 8633850931400998748188) (lf 8117414157133615890572)) (node (lf 59926672416805) (lf 136904835916005) (lf 8265123224305089069100) (lf 59926672416805)) (node (lf 12953575599) (lf 1007723) (lf 125359358771296) (lf 12953575599))) (node (node (lf 954848892909928580) (lf 1728595) (lf 3359063) (lf 954848892909928580)) (node (lf 53330676293661) (lf 1826911) (lf 116559775957036) (lf 53330676293661)) (node (lf 12819226791) (lf 1071986469458493610) (lf 8412724206189379584058) (lf 12819226791)) (node (lf 9445602263833815416992) (lf 17248936159) (lf 1103500666968145956) (lf 9445602263833815416992))))) (node (node (node (node (lf 1335443) (lf 13624729795) (lf 16040845503) (lf 108863999754248)) (node (lf 14563942549) (lf 14295916739) (lf 3440987) (lf 14563942549)) (node (lf 10805813393) (lf 15101321375) (lf 1409068) (lf 10805813393)) (node (lf 106114751783085) (lf 7315693613) (lf 7822320312737077985344) (lf 106114751783085))) (node (node (lf 9887652997286160605188) (lf 126457260597442) (lf 3244301) (lf 828750302701420570)) (node (lf 102814874558611) (lf 8120901717) (lf 3359091) (lf 102814874558611)) (node (lf 15235113123) (lf 6913040483) (lf 1736788) (lf 15235113123)) (node (lf 1531963) (lf 811091) (lf 9150539933640156676168) (lf 1531963))) (node (node (lf 1140957193) (lf 1053962173398212802) (lf 3457325) (lf 1140957193)) (node (lf 51129505521685) (lf 1794139) (lf 3416479) (lf 51129505521685)) (node (lf 129204361732267) (lf 1603340847951945764) (lf 105564659515436) (lf 129204361732267)) (node (lf 12953559213) (lf 2040055) (lf 136353669906516) (lf 12953559213))) (node (node (lf 14161191059) (lf 14966972619) (lf 3375425) (lf 14161191059)) (node (lf 4228112411) (lf 12839366271999406669852) (lf 109961632350236) (lf 4228112411)) (node (lf 8707709974640019669132) (lf 128108541542600) (lf 123156845821996) (lf 8707709974640019669132)) (node (lf 1581121) (lf 893021) (lf 128658162139236) (lf 1581121)))) (node (node (node (lf 872488965) (lf 1876163) (lf 140753462083774) (lf 1044953867785797640)) (node (lf 118757994446996) (lf 1744981) (lf 3408225) (lf 118757994446996)) (node (lf 123705863938193) (lf 1843297) (lf 128655343566906) (lf 123705863938193)) (node (lf 12550824099) (lf 1941733) (lf 119859653066816) (lf 12550824099))) (node (node (lf 10537279629) (lf 44535120453641) (lf 3162395) (lf 1044936279760633894)) (node (lf 120409073868947) (lf 53332287332425) (lf 3539315) (lf 120409073868947)) (node (lf 6778363941) (lf 15772459235) (lf 128658162139236) (lf 6778363941)) (node (lf 105016045559963) (lf 2007251) (lf 8265123246295321624660) (lf 105016045559963))) (node (node (lf 3288604689) (lf 14027415693) (lf 3391797) (lf 3288604689)) (node (lf 88521223397517) (lf 122610245066907) (lf 3539325) (lf 88521223397517)) (node (lf 129205167022243) (lf 9076870068535266394278) (lf 9150485875051465343020) (lf 129205167022243)) (node (lf 1564735) (lf 206716307046488) (lf 9150593986731289870426) (lf 1564735))) (node (node (lf 1220629) (lf 53331750412361) (lf 3522881) (lf 1220629)) (node (lf 14966595743) (lf 14832853149) (lf 123155772080156) (lf 14966595743)) (node (lf 3154468903) (lf 59930565173323) (lf 128654404042796) (lf 3154468903)) (node (lf 106115691389105) (lf 2105565) (lf 134705744510984) (lf 106115691389105)))) (node (node (node (lf 2483200005) (lf 1876181) (lf 17249018081) (lf 972878683977744396)) (node (lf 118759605141652) (lf 12544200349672429731860) (lf 3391845) (lf 118759605141652)) (node (lf 123708011454609) (lf 123709890961617) (lf 123158187999296) (lf 123708011454609)) (node (lf 2523156) (lf 16040943847) (lf 126456722931776) (lf 2523156))) (node (node (lf 11611119757) (lf 15638143177) (lf 3490077) (lf 1044943977549987910)) (node (lf 981886983952621714) (lf 136904298930389) (lf 3424633) (lf 981886983952621714)) (node (lf 125355399856260) (lf 15772442819) (lf 2031736) (lf 125355399856260)) (node (lf 855787295844221098) (lf 2023603) (lf 8634085149367948017748) (lf 855787295844221098))) (node (node (lf 14027202705) (lf 1712269) (lf 3522869) (lf 14027202705)) (node (lf 8117414157133615939732) (lf 999920078253801626) (lf 128653330300956) (lf 8117414157133615939732)) (node (lf 1417261) (lf 57731273498697) (lf 8634031084182186917932) (lf 1417261)) (node (lf 106115691405487) (lf 9445854497302812360920) (lf 128657491050586) (lf 106115691405487))) (node (node (lf 14295408787) (lf 15101206729) (lf 3424597) (lf 14295408787)) (node (lf 14966579351) (lf 1810645) (lf 128653330300956) (lf 14966579351)) (node (lf 11745452199) (lf 131407411962027) (lf 116560715481146) (lf 11745452199)) (node (lf 9445602264933595545776) (lf 1153055660864929980) (lf 1103509462121775126) (lf 9445602264933595545776)))) (node (node (node (lf 1351813) (lf 1630279) (lf 3449251) (lf 828750302298767380)) (node (lf 10404224882845128286226) (lf 1540282755513466950) (lf 3539301) (lf 10404224882845128286226)) (node (lf 2886000675) (lf 9445746397716005191840) (lf 1572928) (lf 2886000675)) (node (lf 20804255782) (lf 16040911023) (lf 8265096218100487585864) (lf 20804255782))) (node (node (lf 1695889) (lf 15772278987) (lf 3277089) (lf 1695889)) (node (lf 51129505521691) (lf 15101272265) (lf 3187075) (lf 51129505521691)) (node (lf 15436464295) (lf 59930162520101) (lf 7822284272944942678060) (lf 15436464295)) (node (lf 855786745484361882) (lf 1108019663920054450) (lf 125358553464916) (lf 855786745484361882))) (node (node (lf 1812127763) (lf 14027448523) (lf 3359035) (lf 1812127763)) (node (lf 2214846491) (lf 6241869853) (lf 94568469331996) (lf 2214846491)) (node (lf 59926672416781) (lf 136904835915977) (lf 8634058105779951190060) (lf 59926672416781)) (node (lf 12953575583) (lf 1007707) (lf 126458870415456) (lf 12953575583))) (node (node (lf 253975) (lf 696403) (lf 3408215) (lf 253975)) (node (lf 10625612834976808796176) (lf 6510338139) (lf 123156845821996) (lf 10625612834976808796176)) (node (lf 16040452263) (lf 1062978719843958954) (lf 123157785346106) (lf 16040452263)) (node (lf 6644392003) (lf 17248805055) (lf 134704671424600) (lf 6644392003))))))
set_option maxRecDepth 524288 in
private def p12907 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x108a18cc2fb01b90a5616e828105290c5e221848f0625012618b831907ed009e024802688570c6c049429f853e120435441f580e610ac218402982b600a20f9c1f503e51c660a181a88e2f115c0cd445388a60d1a38ac3c707ad05860b081968e270b743724711896a113c0cb470f87960d42196c32d06911c361228378884f109c039470b85c20c42248c1c509211c2613f82208e0f12bc0ca470588a6065225bc1cb096d124617780ab01ad119e33d849081cf0bbc1fb40e581ca039c233412987720ef40944703838606e2167c2cf016d19560e2865480d701ac0404701821e0f5208bc11704f20c8237fc1cb01b2134403180b68dfb026411c82d68df7040c37a41c183820fda37cc3cb0811199620d86648def0ca41a046f585ea0c82379c0ed0d9105960e58393006e059223bc0cb08ee0a62378c2b90d750f6620c82bb07b11bbe1e382c107b1187e13b83228917122c30ec47905291846186840e817b187c30e80bd0c211bb60cb84570dd712f41e943438686114e24d84528dd301bc06d46638cc60652373c4b5089e0652372c281052d1b8e0cb845708f51b8614282d88843068421083d08dbf0f8423846dd88c2116a0b0c45702c11b6e16d828105620f4c25a844305291b660d083d30843108425e46d7801e008c34486908dab042c06c46bd8d7a0a520b0c4bd07a1049e227847102c2066a092c125024e0efa1f5c3f107d6063c369c3bf024e06f2368c0ed00891b3e02980ef0089004e30c80130c411b3632583d08d970ca41a246c982f20112363c413081103c60c481c7072600c40b2406981e201a4040446b8cf611aa25bc2fb096d10ee21d81fc87b70b041ed443b88760c8a362c27f05460a5a361c2c105ea0c7a360c41907ed1afe0d183d88d7b11e426246bb85d60a1414d46b98886125c1a083a705291ade17680370d6b02ac06d46b38cf6065a355c2a70d560a5a358c11103f11abe176824505a51ab617780ab05a91aae23c86a989760f4a353c4b507a51a9615882948d470ed4169464f83860fda212c2dd0849043e32781ea8207043c08180448d4301ec14d469f854e1a5a34ec14b06f51a6e04480d6898313041e74699829606da34bc4c107a51a56338848708be0f4a212c281059901460288044848f0bb416c402781fe109401342018402091a09bc01b026d1a4e199837889a30bd406e44cf82ea133613183a082e705cc0c544cb80c603a406680b089630e2425840b5816202d403682d287eb0ce41fa420b85f20fda104c20b04120efa0f9c1f307ed13261c5837e898f03e40f244b985ee0fda0ecc1d9008910ee0b980f900ad01860308080884b109421d44b1865e0dfa213c42b084d0086007802082d7013c0b544ab89560792257c41d089912ae0c08408894b0e2c1fb4185871614d20b5c16b0309108e013842708460082251c38d02c908161f4846f03d5080e1028203077d06160c2814486e70f741b942c987be0b22166c3df05990b2e1ef82ca84f70f7c13d41ad87c206b20d5c3e10355125625c84aa88e3131c257442b896210aa237c47108dd115e2388456887311c421c4493892a124a240c495090111e624a8478886f125421b449b894a126a20ec4d1083910fe251843e87d3133c1f444c5899a0fa2257c4c507d112b626583e8894f13241f443a9895e0ea2245c4ad0751107625383a885cf122c1734001883a0002223c04d088d10be06f842e8ce30f7c33843db87820f6a1a4c3c306910f5e1e083d685370f1414d43d987820f62346c41307ed12fe1c783f6888f1a34010442f80ba02ec04f43f5866e003206ac4a5088d034e06a83f501a510b625f842e84c30afc191405780ae09840224043894610b201fc03f0086062a348c00f005100ee01d8041031512a626384a9075104ce09081328d1f193c0f6468d887a03fa345c047004e008c344c423084d19c616d828305fe0b2a230c4c708c1193e22f846a89870f44260c3e9096a131c26244b7806e0372242c671062111d6263848488bf12e425b4443898e11d221ec43d084712c4211443389a2117a0c2c44308660612212c4c1084900e601c818489430ea41f4864f094d112e025815b0309112621284338982112a214c4a3086504e626384a0826b04d40028138807300e422484bf0851117626183e88843108422e46838d06117a33ec67d08bd1a1e25a844f898e113a20fc4b7083e11ac0f4422184420a7a233c1eb0342119c22cc4d108b11a1607e81ea88a311440f5841f08d51a0e268844c8d03065c331c3e90cc61142255c4ab075111de21a84b908ed19fe1e3840a8913122424a846489071344241467d89a212ca23ec4d108f9054e0dc81bb031e054a33dc4b908a119e617d802f021e036233bc1270ceb05ec0a94657875a195a339c1c907ed19c625b84b9092119be152866d84fe0a52335c17902a50f6e20b83da8cd300ec01f830c8ccf1054332c1c707ed12661a383e90932198e25c84c88cc3099c123465f85e6097232ec393075e196e17d81cb07ed19661d786578392195617d83f68ca70b24328c3e90906193e26884c28c9b048c0a8464b896a125e26384968c930ebc1c9864785e60fda13dc2db059509d613a827b0089191603680b28c870aac15385b8850f0a1c144800c8c830e1429a41a987c207440d4463f85b60f7c17f82830591) (ReplayFast.packedGroup 6 0xa7435383290aca1d941c3869683230a7405381530bc6064410d856f076d15160e28241066202ac00c829d0b6e154c2d7849f86521ba200cc2410032127c15882e1038a0cc405580990d2a15141c383830abd15163be85438ec2157a24fc0190482071419880ab0132029c0a9856f05c209fc151c78709420ca431a85d8848309042dc82a30a860f7424f45438aca04bc153875e893f0ca4153827f0d4d12563ae8293093d0a8e05385e48483054c2b782a300320b8424a82b104821d7c097863b0d3d090615881c501560bbc37686eb0c4601bc23783bd01ae036c16c80fb0066090432881ea892b029c2f5801905c20f741948495094d0a8e0a982a3070e150c2a242a38032166c15882e10545166e00c82e1014e166c13f86f387ba0e0c1dbc3290941027e1c383830aad006605385c702a615bc00c83b7013d006605582ef0c460ef400c82d88c4702ac31143438ef201120c7c6f30acd041e1a1867680f30be405582850c460b6410c8078814f063c0a985dd031e17840c781070e0d001e0e28007014d1c1e2b3832907ba1bce2e686e9825e0a0c383408588221c9c042830c80330bbc05581c5048200643c246e18ea61582369c12f0dd11a6e04c80d68adf15bc1c283830ad519d617086f68ce30b6c2e9466b8da619aa328c1cf041d01e61208784803301e400c43b785c20eda308c219041a1e120c7c411078219541c08153020e14c40c785cb825e141a0c7c59f0cc60b8416d85b10bae1c142e5410788220f0432a82fb038a02ac3088623077a063c12386ad0376094c18581e101b2041c022463b87be0f742af459f87be0f742eb41b187be0f742e8418f831e06c42cf46358ca219c2042c4110cfe09b439340838106021406b462385f618440e281bd037205e40f1875a8c230c2411e82d6868706541a983428b9f0be405586e08b970aec39d86768b770aec33b45ab825e15822d3c66b037a001c005828d0249167e33a867e85870b0c214c3610ced0ffe20a861087f70f2c20543f989060b2a00cc01901b50ede16d85b082a70edc0a943eb81161a6a1dbc4110ee9027e321809e8663076c1db42a38efa166204fc77d0b85000602e809f0852000213dc28104f50a761ef83dd0b95089e2e183850ab1086e17082dd0b9d083e0e281b9031e1e220c8c5cf050216ea0a9c77505f607140a980ab041e0ffc0dc83bd03220b6410d83ea841f1bcc218415382a61dd420a81a482a70714107821b0eea085c10982a3058a1e24003833107960fe41fd822702a6188c31d829d0c690a8e2cf82a30556169a198c007051a0cc22d4c785036d167e2cf85a90b55167e2dd82ad0b3d16ae15285aa82a701a4040804102a5169e15485a68f171e140dc4789838a1e1400680a7814e19aa3c2c18f032200321dbc1b9076e1e123c3c3df07ba17623c2c41503b6054c0dd878382f6102a1f5c0ab0eea09041fc83eb00191e061f6840a86ef06dc1bb83be8eff10540ed840c86630f0c0c78331077d1df61ee86968ef7175c1c285608ef304340fd4777808203e40a9477587860e3c32a475b8eb60112374c4a7095a19ec06a819902c60094374476387be1d8a3b9c46903d91dc607e84350195126609784988eab056c0cd46b388221d522b7c5e7070e15ba21ac6b30869032617180c88edf0e1c3b4476d89e20e1c26e42c985060b2227fc12f09fd1dae3a985628ed304bc331466b837a19ac0dc43bb877606da325c64b079d136e1c1838509b5150e1c185428def154416d8552883f107c1e846cd87061b3437b475783061d5a30ec38708e1127638a861d09391d9e08480dc8ecb0b7417085ca8ec70a0435e46a789521a9a2a1c3850a85127e24f86ca815b02b40f182d5076a103238fc2ab0b691bce0e282ed047a02ac38f82d5077a06e412880d90eb61bca371c6e30d891d86097875f8dce0f4a3aec3d3096a125c365475b805e041c06c4759804a032a3abc0fb03d91d561e384088ea704bc0ca471f85de071438f4751875e0fda3a7c26900891d36158871780e21bb2102c0fd0409127e38b849e8d0f0ac437643a5832e1a1c1e7428b851602bc16a429988aa115c23c83e9074a0a623a5c28309411d260d2808c8e8f0aac2e54745838e1b02265c4cb063d1d0e20887268e830ac435283d4892b09fc24a473f839e067a39ec3c1082e0fda347c68f07a51cee1a986f68d4b12d422186a48e73104c37c473387ba0cac25487328e6f0f8434045a9856616a239ac4af032d1cce25a83d08e6303f406544f789ee01c42e1446b832e11ac0f646ab84fe1aaa246c48309191cbe33d84868e5b0eac1fb46c187821b0218bc2a300e203f418b86c48e5709dc15e831c8d5701c43554729821e0f4a0c6c1710319032607e80c88e4f0f1c2064725870613ca391c3830bb91c861c185be8bff06942ff46ff85561a5a23bc2e508ed00a617a86fe802b0054014471587061bda361c10b0d851ade0e286b68d17003c345443185de1c82175c2eb08611b2e1c186ca87b3068c1ec46c585c21b12348c0470d2101b607a806c8cef104438a437786ee19da33fc4110cfd19360bb864c8e4302ac16b471f81560b541de81bc8e3b09b40bd80448e37044437a4431815610c2354c061012d1206209840c8037006c03e442385e20a6a167c00f084501b603682ce88630a1416a4423808e)) (q (ReplayFast.packedGroup 6 0x30431341778a6e14c41aa853282a3072406c4125824a054205ac0f3036a02d2011c0e10045025604a80f70d5104f620b83228247048c0bb813c840f09941038228848f091412342d585d20c0c16a413f82fe04fa1b3c6e707a10d7e0378422868b0e2c360433b89120b2a058c0e901610cd619982d8837302ac1de81b886430be435040ff896a0136221866c8047013407f843d0045067e0e8819e85d7070c34c42d9871a1a72066c2ef0199012e20d871a802b012c00a415f882e1b0a072c41105b1037e06f80e4824f0bac1f1815f024e1dca175c471094e11a433d875503d906260c48187008908ce20982e904650b661e3840903021c9a163c3cb073e102a15ec4cf081d0a8e0388196853b104c377428d8572108a087c10f07a109e60ba86ce8477077c0ee804484670c0c190422d81fa0b8c188406780ce062a046c0690119086e0e4811109a107a607680d280db01ec08582b9063e034c036829a82c70a9c0b1415982b207a2107c3f101b908060e881aa82e314fc170854080cf05c40ba837a803f0cbc1a4801f00cd076607980b683af073c0ccc451032906460d28092826708b4119860680cf0cbc1bf8133069100b60328067077d00a60818045005a00a2083c1d703b1001e32f820104761982002c005000e0a8400c82f5038a104c08383c507ee0bd4085821a820f006420982a105ea042c06a831f0322066418182bd020d066615382ad0a91064615382ad0b45058e1568586820f0a9c156859c814709341fb4007800a0a8400c8107000e028c209855b05ea0a940b141078ade001400385eb00320a84051820f0b8e104c17a81c5020e0ef41d882eb07ee0a34097825905060b74085831f01b2037417e809900de0b2c3978198820f006415080a307ba083c13982790b8e104c0e28623059a041c053828d01320a7414182dd05fa0642107c0190407104c15082f5058d041e0dc86c90379028e3088106800f00642098005054219dc00386c30146080c1b381e1073e19fa0a6c4530329041e00c82cd029a078410140cd81560b62002c10700320bd400283c5038a104c1fb82a3029a0ef414d8219041a095410780cd0645053600c81c5059a06dc101814d043208343c442a3820e078c0f082030031086e12a83228407104c17a80a7031f0c7419183050205041e00282b9003100ce1ad8520800b001408380330ade0a8c2a1818f05ba080a019c033000a0cd41c183dd0ec2086a19ac10705470ef41758018806700cc00242038ec2155a083c6230ade00142cf80330436041c10185d684371584101c2dd0d2d041e2cf812f092a1a5a019c7610ab100160028107077a086c00c82eb0f0e0a8c01985710bb20b743b4403385461e1c19480330506080a019c27f00650a8e3c3855b0b8a127c2d94107820e00640e282f50e7a0e041de82eb0b860cd42eb4107854600640e282f50e7a0e041de82eb020e0cd616e8762820f1584194812f0582041a175c3030d590a8e15185590b620af619483dd0dd10a8e00c81c505ea1cf41de80ab05b2094c36a428d8ac604bc15140a3838a028c3bb419187f21172003c2f50216001a067c3c9082e0af41af83d6800f105c15e861e800b033c002800705ba171a003c6230bb500163118007038a0f041e385a70322071400c841307820f1c14681e1000a0efa166c1c503c6028c0dc42038bd615cc3a98329095d00ce257876a800b028c1e080190406029c01982cd0676001410e42cd88260bd415e82c782160c8a130c455048311e433640cf8c46033c12082830c460f1c3c3821b04c20edc2b842618c460f1c3c3821b025e098214ec1e1036e05ec2074261895a126c35e86cb0b89033e14e82c70436033c3b1855a82c7153c08580d584ee0982067c3df0436117424184ad01aa126c14186230032104c003812f02c6026405182cb059a0bf411c840d03c20bac1f980a705ea1bd4067825c85d706441df83250689058e3118019082607140dc81bd0cf2169c0f081e302821b241f980a702c60c14012840904d2197a163c1c500320f042b780070c46169c0c883bf08260a340f08283040600cc19d800501320f7c20982f508ba120c16582fd0e56087214ec6230ef6175c1ee83e908ae1b82019c0190146029c0e283350f1200cc14e83050206007418c429d8826102437a839d02050a361bb840a84830f1c2ed4191876a080c146415383c21e0c0db40a784f209cc0224019814e09040a980a70a5e054c2b7801903220f7405386710dfd06460a980a70321063e3758457032a04bc31d869680f301bc376401980f20062053c0190c22029c2f0832907ba0064202818f014f029c155829d014e054c16d83df0ade1a5a14ec019014e10142b0812f053a0a8e38286ca853b1d1c3b040a7853a029c151809905d50a8e16d83df058e086c3a5821b074e0a8a175c0a7053a0b6c1ef801905f2086c0e281bd02820bac194874a85d7086c3698570853b0bac055829c85d7006405382eb0bb5101605582eb838a06e41e2828505d61014335433185561a5214ec0a70bb5086e1c383830ae1006600c821b0483054c2ee421b843600640a985bf05c209042b483dd0539090610d8153003216fc15882e104810a762b7869e8483179c1ee83850d2d086e00c81530323029c2f44019848200640e28331015615140c882a704fe) (ReplayFast.packedGroup 6 0xbdc33344db8422074a257c2a70e3d027e2578717013d134e28c83550a3512be26d876c8447088c186409f813e15541c285bc86b312bc2f285b486170c2c269852283a7074c1ac455d85c21a5a246c5c10bbe1d3427a41d383a61482196c39309190c4e16f85d28463179c2b58583028616520e9c32d042e0d6c2984039856a0f4c25e846f0976124c34280fd05c6074c0ea868f062609c41378038826704cc30482310c650cb619685268a9b0f0c1c7859a865b0a9c2ce8353065a1d7a26ac0190bc2164c2b381430afd0cb6095832c886316b41c2854c86170b9417084d48287050c295420987a61c5c3af86ed097a13cc095806f041109d618586f705ba15720b7c275060a05ba1b9c14308621bf41b9461185ea106c339439187221992303c2a70a4d17a62f485268bff14b417085268bd7190428345e98a5a1d3426c43598a420d64299458985560a9c2c442b785b60ada0b6c16d007110f6089854884eb0afc209853f04ea10f22ebc2e90bad0d0e17286aa82df104c0b7426d84da0d0a2f2c4af05ca13b22f1c33f0985168615385a086470bcc191420988de08222edc41b02220fba21dc111087611022e7c2e3098514fe183853e8997071406e42b785560ada1afc27d06bd10f621e804482df05bc204427985e2104c14286bb05aa0c0c26541f1882a07c413c405980b208ea17cc07b03920be41e2841507ee072417c825b0ecd0e9e05b815080530c1418381dd0051037603d82f90826042c15c83a701b9154e12285ce885b06540cb812b00de08221dbc411076d083e1e3816f0d65082625b87570b45059e0e5816683d3083c1d181e90819002e005820880db0be403682b902160e9e12b8322831f11040c7830700ad063e17a818e856f0bfc15b42e786061aba0c7c413031d037e35185b8817f0e4c33340a18402074436c80df03d6017c05f80a1085a0b9a1a2c3cb03f20dda0fbc3930e8904f6160810b027905560aa83a702f2102a0c4c1c905f60d120bdc38b04f5059e1c9803702cd04360fb81df02f60624086454f87ca0f8c1aa85528777052c1dd8338829f08640a741b9838a06e406641b58a9e06d4123454f87160914203837c84531abc11483b901690ece0e280e6816b0bb4122854f016a0b5a1bac2e906060ee41d982d306ea16e2057c1c50d69003612380af00191766124831c8baf0c0c0b785b88b8b01bc0cb4335872e0cd22dcc3030d8d16de0f0839b081516ce1cb86f887db0c0c209831e87530ccc1cb837b07da1be20c6c3df0ca5014e029818c802300441d445b180de05822d7c0710dc5169e20d811501a905660e881590351168e0e58037072605a21fdc41307f5161e16e85868b3f0ccc1cb870e86ff0a14322417b847607da092c37906fe05ec09242998532065a2cec0330a610cb61c7832c89f3163c17f85928973070c0db42d9861a104c205416f8826120418f80550639051619c826905b1047e08f816f0289128e0e1814b094512361e284b884f3102c13c840c889710540ed83ee8893072c27c433b832e1a0c100401582da0054224844a84f70e5c34941ab84f612341164091834a0242023c33b0355008602380208ae70b8c36f45638b2a0e0c2cc44ab89e616fc38b85e880ab01542b1448589561212002c33d000901ae178806a88a710642b944418836114a18bc2f3088108f6174823c818b0ccc062411785e6045a0fcc41303f10c3e172831680db0bd403640d585e60352185c30f0ce902b618580ac822f106c08b455387aa12d424b845f0681121600c83930ca9043608681fc83ef10540fb42b7890a0f4a035c2b70535018617882b700d6018414d443b88360bd40e4843b0aa50c8615c83208b370bcc346458785021b94165806f0d35114e17a84528ae70f2435f45718726193a2b4c1d1035602ec394456384c61522263c3c707b107de0fb840c89570e2c32a444787c212a2080c54f0772091a070c0e102010ea6070844686970c9c1d4413f869604fa0fcc3cb060a0e7420441f7882a07e40fb827908150826104822482fb05f426344a7879610321d1c4ab08190d0625383a3068102ce03180b286af0d5c298455b87161c32220c3ab08810ac615884c0871b0e340a581c302cd05fe0bf874e8aa7106c0e486b086730e340a5837e829f0834006c00d0672053c2a7c2450991082e0e283c5041515260c086d087df07240fd420f87de083a0f4c0f303d111061c9866481830f7422040bd818202f2220c3df07c215e2021c0430881151602386d680fb007403e4543878217fa1ebc2c107ad14fe082831e89a70b8417184d287e701c41f9452b87a619f40d444e985ea1a321dbc3930cb50816171820483270f2c19983b68017002c0048192899f192c38a44af85c60b84274434383960d0a256c10900f612da180c1c3060205242d44301801a02bc3c5423d847a0c04169449f8726061c0c480a7047a197a24dc6890d21125611f8378891313fc295434383120d0a229c111063d11462df83550b8110f608983228863050c0d64405871a0ccc1bd419d8c5e18940ce863087f30ccc1cb837a87e70b9434043bf878a072c105412f825e0d9a1dbc397069909e613682788453091421840c587960e5c1a740c1818a030411440c5818a08a21d3c17b02a90dde20a823b0819099617284708453185405d86128183))) (q (q (ReplayFast.packedGroup 6 0x79202fc2a700bd07561998397079619341d4837b02fa1e02080c201020206a205ac30306ea0b9c05a85228203050404c8100837b06f40d880b2836f094425841b1836e03cc0de41a180920c5412682d2826711442e3412987be0f842bd411b84861322061c363008503061c185308013002410e40a184760af204fc09f0a0a0cac281409f8a1213ec27e8447079d024600e821c808704cc3068639045e18da01cc0390086074c0608043013e024401c81d30a3a0f4425a84bd089e1184237811b0a1d02460488043013e074c1e884b5089e12f423784610a1e1472048c043013e074c1e884b5089e006404880a10086135a050c2a30a49024610b80398122074c1e884b5089e027c021836702c201bc01c80a1018613c415185bd0de206c42e882df0ade130a061c1d302c201bc1e884b5089e04bc26e82a30aae1bc4146855f0c7609f416f85e30951028605080050a5d00e6021809f0122028400c85e703a604bc2b284dd0e9a155c10880390a9502860e983d1096a113c23084bd08de143a04fc09f0086074c05080c1842e13dc0b040a18086027c0e9851d02c213dc0e983d10966116425a8461092e0584037845f06ce04ac10884d703420ae4378828d04fa086406084a90252148406180a1067e1604156856881870b7c06182010af106860ab852100721782098c2e907d9030609480c08143074c26183410361027e0e983730123010c2cc407980de04ac0294073801e009a021c043013e074c1e884b5089e01cc10b821300be0a8c15984e680e701e40e983d1096a113c0cb806f0086027c25e846f07ba0f3410b842d00e6024402f8293056610c42614073842e190a02fc2ad0b49010e021805f0a4e1c5c26c40438142042c04f838f00be01e40e983d1096a113c1ee83cd06ce065c095806f0122010c039829105ba1a9c1928349026214a41e884b5089e065c03784910ace0f2c0a1c30304ae07a2098c3cd06d101ce0e983d1096a113c25e846f085a01cc08dc1c50a99010e1e680a100f2074c1e884b5089e065c037810b0172027c179805f067a0754021850a8143028402f85e88143017c03c81d307a212f423784b5089e10b400c827900e70f7434b8385044e14f413f852b06e21a9a02fc217013d010e1b383d1096a113c0cb801709661164230814303a2080429581a100be046c098804300e5027e0e980a1013e0f4425a844f079a1b340cb84af00de082404882a707a212d41ee872104c9082615685a0813f028404f81d3079a133c255409f8142074c267809f041215ba04fc09f00f2074c1e884b5089e065c03784cf0216028425e846f07ba1a5c21685bf05ba08c424885d283ab071406b813980d21d2204fc1390142074c1ee84cf06b21a5c104809e827301e409c81d307a212f423784b5089e10b400c835e8143028410882e08273074c36640a183a60f4425a844f07ba02840ea81390ade130c14381d5027202842658230827307540508079018e0ae40e983d10966116425a844f07ba0d9c0cb8139025601bc21183010d2e0dc410c81290a56160a180c3d1096a113c143c19700de1bc418984f2818f01ec14340a183a60f74050856f03aa031c0ea80a1003208c20eac1d3099d031e0ea85dc814301e40e984cf02ae0f741b982110a42028439180390e4902861e884b5089e065c106828f097a11bc230869703aa13b416f80c70b92028438083e7039e086418041d589c213ca03fc1d500fe06821b9c3d1096a113c25e846f08590d7e28681430a0105260e882010176043a09cc19706be1a9a03cc07903a6052409c416386061ce209cc3d1096a113c27282a30b1901e60e9807907e2037408584b902c60f3c25a8513050e145c09c8443052a145209cc30309b6074c1e784b50272118417a827f0a7e1ce42ba8547072a0dca29fc1d30e66165a28bc4db07ba124426182dd0b1d144e1e7806f0e210fc628980dd81ba0fc40e2806c89730f342d8809085c30ab42904287821612da048c2f502160afc048806901ae0fc406a416780d2023a03cc1490b120f740e983cd050e0b1417080790a820e140b3407985f60f340e5803700f2036c034819085c3074c0a4858d04fe0b82143c213029212e40e98589079e12d424b8286897305242c481d307ba133c2c585630561052610b8148850f1c542c8414983a61b342ca4129850e0ef4094814902761cfc25c450f832a14140ac850e82cf145c158851280a712dc2d1805302cd148e1da848089c30b8c26044db870a151a094c287029204a2177c4130a7d04f617a813c815f0bbc05743bb83860eea170c2e10e810ac617082b087af105c1eb44d587c2198a00fc389003d0c2e07982d684f30c2c26a864304f1135600c830a84cb16fc13284f284f31354170858d0b8615640a1857683c7078c0f08044818309e4060448b82220bd410d806302a108262ca82090b7d111e13f844709690f9e27082e30af9074e291848b03a614b429a83dd0aba0f9c26d82110b7e190c1e9827f0d491576108852d0c861574293448b8916042c0e9856b882603522b3c30303f2104c39c839f0df5136e1c185348917136c0e982130916136417285268917159c29a852707ba0ca424545678b7e1aac279448b854e09fc24545558796175a291c21303a513d627a835509e50af615e81fa8a370aac29645198726) (ReplayFast.packedGroup 6 0x13a02bc3870a0d008e00280390716009c002803906660f340d2869707960e5c1fc86010246008a027c3d5096a0cf400283cd034a0d94302861d0a0d00f625e846f096a113c216858880770f141c582850aa6091410c82470d5e02a41fa855b08020492010c03702ae02e41268029004100d61ea84b50886009c01a83870ac209442ac4035825e03e2014c08b011212da00ec38b05f607140148751003900be097800502e20f9401c836d001a02e401782b1009e14ea017c0050072040429c40218c1a008430c4029815608ba013c12f04e9008e1a88235069d0016002835b045200340848023095a12dc03786430dd9008e002801186b614841088643001f1d842834005801a0be400682fb0392001420a8011072602fc39683b10046003c08482fb0726072420a872d017e0ec401186570cba00dc25b815100c600a401381fa805307642ad84070d5d008e20a81c903b60b340a9877f04da102a007c1c905f610541c9872d004607c4007402382ca025c2d1400f83920bec20a83930e5a02fc01b83cd067a12dc0a880630c86003c0ec80230c06043402b8364804707bc01d4011801a04240068005007a077c19e813500520f340e4841505f601641fb80670cae079c05c864300d20f5425a849700220c64017823b006a008a008c1fd01120042011c33d0ade023c162822b04ae0d1c2fd85f70be617bc00b802280cf072420a81fd05f602e41f580830c8600460f3801080b300340e48415005200f40ed81df000a0bec1c5825b0632054403a80b70c86019c02b825500b1015e184839d0df100a600681c9007a05cc0178028807b1054002800d039207ec01e802f00ae062c0ee864300cf04bc0068019079a027a02bc4150716195c033403d801a0724014c005063201bc32183a4804f1cb4206840b01ea05d402b80b705a20972007c4b7006e055c0f380b9001e0dac1158237004e00a41c982fb03e600ee0b285a3024204da014c60b0d16185a013c5ed0d1617c2007c0290c5218c430c80e3004e003c3064029811218ac31e861b0c1e038c03940118bea17b42fe80110bf1007612280cc800f0bec12280a505ad001600682fb0222001401b8393062e00a40a880e1062a03d4062800701e20992002c00d067a0074002804b06060c141838265005e08ec02285db02ea096c01d401d88360bec0e4838b094a19641d582e701c20c1418380a1007a00bc10d8213003a090c2d3821c814308ec111803a8097044420d81c90096045c1a2827301410386025811704e60dda062c11105f600dc0a880f50726127c16881650bb605e410940298052061c0c74029822211042ed8131089600a204bc12102a900d61c5822309290036006833d012e00d401c83cd018a0cd40bb40c5812e00e4006803506b614840758353071603841fc8123018903861aa833d09ea15b407085d481d702d401f8211028903861ef82df0edd00d6006835b0a420d4c04b8039071600d41fc827b03aa03140c98141048a051c09d821f01c203ac08381a90dba067a083c57b044e15fa075c4e309de0aac29540e18b1e13e42c9828305560a7a01ac355079a0cf426984f50b0a00d42ea809d067601c41088132806b02d410881b4801b025c01c803506ce04ac01883d1096a113c09780e101d6084429082ad001a15841ef82df0506178c353400d841a0a1410c800c81c304bc1b3812b0062137a01ac3d1096a118401a816106ce04bc04b80e10252041c254833f064e130c16f82870ac2051c2ea4107820e0524141857a820f0a0c2c740e187a212ec24984b508c20d9c0b08035012e00e41c580b5048a09ec0708107029215fc2c285cf0556153a083c5750ae6164a070c039016a11841f1833f095209f4357824705fa0264104851f055608b201ac09700720db41e8812f06ce12d409684610069013e1e884b308b212d423081d1033e06a4210810f083e047c0278445087e038201ac4e509c606a40e8810f02d6107a018c38b0386052c1c680350062046c3c285a90362078c111823f06f903e61ea84b50d7213041ef8550812f025c0e9835b06a6041c0e385210b4e105419681b5072e0ccc2ad80f8836b0d542464107812e0d6c290810704220cf41a981d306b6148420a83cd028a05dc07cc397066603e20a2c1d307160914321827b0369041e1ad8228812f0a4c04b83c50a31025e1e884b5089e025a078c39305e619941d883ad01e100fe122833907760ee401f40f182960bac0a280f1020d0a1e14382db05be13ba143c5cd05c613aa114c5a70a4106d61aa87610ad9046e19b811a821b071c086403f836a08a201dc1c9082a0a1c205803b007e0eac27483fe852704bc2834291872e0fea143c10907dd09e62098409099a1bd2132c11105ea122c1d340eb8ab20a8c26f40978a4e0a8c26c402189360082049c097012603ac0404257846e0b12128c2b3052903de07b808e8183030429a4051814e084c028832284470e6c1cc804481f30f2c37c840b069a03e4111424d8c1e0b3c30d41dd882a07741634231828208e42584147828e00e2117c24505da091c16b83b907fa156a113c0fd056d07a61748303082608cc045831c80b3105402c81fa828f104c1cb84050b660fec0a381e883ab07540624213814e197a0dec14b0379030e0618520841315fc100859282df0afc0b741e9860e)) (q (ReplayFast.packedGroup 6 0x120c16582fd05e6083a010c283078e0b0417882ef041e00a403082fd060a0b2c243867b0023065c037806b011e0ef40898045009e07840df400b8582002426c80030a520b7c008851f013a074410084630cf60a8c29382f10506011c17e820e80130024085856a8013000c2948521001214dc06e852705ba0acc07f83d280130a7408582f5002206941e0800b0d1a00242278197027a0b04037816700e9002e0048461089e004428f81cb038a141c28881970ea61c640858201035201bc2988535013205040db80d2801300440d280030a520f1c1e0841308fe0f5c085815f06a60bf4182802700da002429382dd0ad6148400580590a660d742cf8020804f042c20980d5000614a40088027077a0c8429382dd05ea06941e081c50d1a057c17e83c707ae0d4c09e810b08fe148403a8059036614cc1ae8291004300842984027838a00440d2815f060e04f41e3841302a6029a008c41b022a00440d182f30582025418f40118a6e00442938217011100460088537008209fc01384d900e20b9415181a30582114c22a845707b614cc23c834b052e14c41528036804f004401d8536802300441a184d880230a3c30382f50022074c1e784b5088611d417a8111039201e4294858705fa012a008c0490082004429b80050a62009c1f984d88023106c0c484d90546113423e82c1022a114c2d3831f0a660044290404985e60154179806707020f0c30885eb09b2106c0e0851100f214a4024805f842e149a02ac53100870e0400280570e8a14da020c3df00f214a201bc3610a4100be171815b0ee1004617e8058800f0ecc0dc8253015d000e1818413000616cc03c80390006058c1cf83030826129c0fc801105aa03cc0034011802201e4017800302c60c0c20984a703f20f2c17483af008600dc2b88649089210f411983a301e60b5c12780bc806f000c0b1839f0606104c25381f905d200dc0568007814e001a01bc3af008201e418184130006129c0b181f907960ba40e6843d04660e8c01b830a8087000c0b1839f0606104c25382e903d2029c079824905ad01060178003079607e403184910ace01e40a1402f85d20c0c0018163073e104c2538555010e08cc020802f05ad01060018555010e0924119402f81e6029a003c43d0465000e0038003058204c2003c069000608cc0218303005e01041d08007010500be001802f00f2015400182e9005e01e41818413081a017c0f2828b01021d22034c3030d6600bc00180790b7201561da813905a9010e18182e904be098c06f402f808600bc05a4043800608cc174830304e6022c02f83a10b7100be001813104660ba401783b507560b5406881a0805f0c0c209840d00f200bc07980ab074500be174830305ae000c02f824504f1000e1748303082600bc1da82d30bb2021c001402f8006021c2eb401185d20c0c160820e800700bc03c830308260ba400187430902103c1da82d305aa01a4074811302fe00440bb8365033900463a181a48007044c017830308260ba4001854903020154201826b063a05bc16081e90185000e076801103c216e41da82d500d20ba418186b3005e01e4378810b0162000c18d81908007104c18e82bf000500462dc83b5002100be03c830308260ba402182d705a603a41da840d074606bc017404380f20c0c17480910d6616e410383b505aa01a42098042812309a404883a102260414111409180f20c0c20982e901ca017c1da820705aa01a4021c1a508560c7415f852106d2010a03cc1150606045c119807906060ba41bb808b876a09241694089800a14c2041c0b5074101e608a82730465012604e804880eb096406c407385420a94214852080cf0f0c1c840638206017e18185b90302120202ec05d017607d4217405b878210442424019803a006202cc2a50e11013e364871d05b10126151844d090610cc2128231035900f614080710e6900061ef84a107d21174340818d03fe115c24181950596047400b8000804f0f0c013402383920f0c20a80228077068c160843a801304fc004400b80160892017c3c3005d00de12580a2806b03b40778742801319fc0be86b28007000c004403386ae14ca017c38f0c8d00ae1e083b680530dfc059828c804f0e24308402385f612fa010c53504fe0a9424e4013870e1262008c23d0089003e00782a10022001400683cd002601ec1908289034a024a009c011002609dc02f800e802700340088203001f001401c838b001a003c0e580110026150c2744013801a003c01b81cb0022001401c838b079a0cf408580c7057e00a401780130066180c02440138716197c268824301210046002800d00260d6c29080110042009a008c0110025008610886428027003417d800501720f3419e81a50046055c0e5803700420a3c03d821101b601a41b586250c321884009805b084e00aa010c00d00460014010803d07a100860068023079a00140d2833d004200be01b815706d608dc11586170a8a182a010c00d0042008a013c75f00f21bb2011c3cd000a069419e81350046190c108852106d60ad427f862c80470cf409a8005079a069401c800d07aa12d402b802304220dac302862d091211c416d803b0b55008e00280390716008c122827b000a0f341ea84b500ae118419e81a5007200341b2860509860074017402380ae009c01a85210046) (q (ReplayFast.packedGroup 5 0x11c422d807e802f001c00780130702082c00b84110a6d005e001852d000e004c0d3828f00360adc198875f0dda005c02e4019842e001a008c6b70031003e008800f0a6d004600884d9000614b417180070a3e03f415d86bb0a520f7c17f8283003a1d0c0e7820503d60664234846d0952124c19f83110a620aa410a8520803b001c26c80030a5a147c15d86bb0a520a0c1ef80fd0cd2007407b8085061a073c2038267040a07ac1c0846908ea12a431f832506de0de429a401d806a046200dc0030a35004e00382f70a220f84001852d001e14dc10b85310022147c0e882bb05361aec13e852905b60bfc3798047030a027426c84110b760efc1a980130a0d0046003821707b214c400382f7042214841e481f7008600cc2e5814c801f001c0078009842e14c2003c0030a5a149c00385370c861d3426c80090a3e00e41e9875f096a12f4095846108de014c00880030a5a1d3426c801d0db614a2004c5270006001c29b852d0e9a136400280230a61001e003852700060b0c298800909b2008400185ff0056015c2e584d4800f149c001852d000e16bc26c401589b2149c004c07100061b8c2964007800e147c0e4810903460022003c527000614b42ff801f0a52005426c800701f612442888027000614b429385210bfe005426c802b0a0e006c232846d02b1009e29380030a5a148415785ff04c20652003c0030a5a149c29082af000e06640e7874305fa1c2c23381948043016c28840078a4e148400f8529000614b42ff801509b20abc003804d08d1001e001852d03d6073c0f683c10bfe149c2088743000e0bf4288870b07c2124c262838102ba039c0e58506802b03f403886c508f611bc21c845703da07ac39880150335007e001852d0a4e148415782ff00361154236801f09b203f4038830f035607b40f5819b04e209bc04d802f02d9007e001852d0bfe0f7c290801b098a149c17f827f055e19bc2398443090611f4247863f04421c2c11c853301f612dc02b85eb0a620d7400f401b800614b429382af0bfe0902008c51102b2141a004c2fb011a035a001c0030a6e0024006c00d0a6213641a1805e8017019400d4003878e002c28882c1000614a40108099004e149c17882ef041e0184182801105820bc410782fd000614a414186770012136416f83df089a115c241841d059208e4014835d0a620ca40bd853480530b04178820f060a0bbc001852905060f1c0058511082e0f7c299834b065614c429a83890b6e0142013c3df00121364151803d00e2115423c871300e60a942988521064e033c2994021800614a4141800b0a220b0400484d905be008429382a3089a) (ReplayFast.packedGroup 4 0x3000a131c00040058a6e001c0064003800e0052000c00709b2000c29682e3000201bc28f80fd001e0e0400880090bd603040e180130192032c04c8025000a113c23481ed03d6060c0e781690e06085c0054013800201bc21a4009801e004c00b80570011005e00880030a5a001c26c851f01fa0b8c000806f032e11ac22a8183086e1d6425140138022001c0008013002e070c0de800b0061005e29380130a520a0400783e3000614b400384d90a3e03f4171800100de141c09384768027000c296800100de001c29386870a6e0f04008800f007e015c298832f00fa0f1c0164011800e147c001852d09b203f4000806f0a22065c227846903a207aa007c0030a5a001c26c82e3000201bc00787370a21003e001852d000e1364000806f05c6003c29a83dd0d01003e00384d9000201bc001852d0a3e03f41718435019600940648099001e004428381c302960e340dd812b03ad004600080070a3e01dc001852d09b203f4171806f024e0f7c0a78528801f001c26c800100de000c29682e30532149a003c0030a5a0004037807b0dc6149a002c5c50003000c00383c50026003c0008485083214dc00280190a610006001852d0026003c28f80110a520b6c1ef80b9034e0a0c17f80170002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12907 : (runProg 5 (evenMask 217) (s12907,get4 s12907 0) p12907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h102 h107 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u26 := (R (R (R (R (R Z5085 u20 20) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5099 u20 20) u56 56) u84 84) u91 91) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s12907 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u98 (R u65 Z1692 65) 98),(R u127 Z3254 127),(R Z6555 u28 28)⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u57 Z2089 57),Z3722,(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z780 u12 12),Z2429,(R (R Z5067 u20 20) u84 84),(R Z780 u12 12)⟩,⟨(R u71 Z1175 71),Z2772,Z5573,(R u71 Z1175 71)⟩⟩,⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R u43 Z1773 43),Z3339,(R Z7135 u28 28)⟩,⟨(R Z621 u5 5),Z2242,Z3803,(R Z621 u5 5)⟩,⟨(R u65 Z843 65),Z2504,(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120),(R u65 Z843 65)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R Z2874 u120 120),Z5666,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z330 71),(R u102 Z1902 102),Z3493,(R u71 Z330 71)⟩,⟨Z657,(R u76 Z2287 76),Z3868,Z657⟩,⟨Z1023,(R (R Z2581 u34 34) u58 58),Z5240,Z1023⟩,⟨(R u126 Z1530 126),(R u126 (R u121 Z2992 121) 126),(R (R Z5780 u56 56) u120 120),(R u126 Z1530 126)⟩⟩,⟨⟨(R u65 Z415 65),(R u71 Z2012 71),Z3591,(R u65 Z415 65)⟩,⟨(R u7 Z710 7),(R u62 Z2360 62),Z4973,(R u7 Z710 7)⟩,⟨Z1095,Z2706,(R (R Z5289 u56 56) u120 120),Z1095⟩,⟨(R u127 Z1594 127),(R u62 (R u57 Z3131 57) 62),(R (R Z5847 u56 56) u120 120),(R u127 Z1594 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1700 65),(R u127 (R Z3258 u125 125) 127),(R (R Z6843 u28 28) u68 68)⟩,⟨(R u76 Z588 76),(R u121 Z2119 121),Z3739,(R u76 Z588 76)⟩,⟨(R u76 Z796 76),(R u127 Z2441 127),(R (R Z5071 u20 20) u84 84),(R u76 Z796 76)⟩,⟨Z1222,(R u126 Z2803 126),Z5610,Z1222⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z1817 u67 67) u107 107),Z3382,(R Z7451 u28 28)⟩,⟨Z632,(R u43 Z2247 43),Z3835,Z632⟩,⟨Z859,(R u57 Z2512 57),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),Z859⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59),(R (R Z5690 u56 56) u120 120),(R (R Z1469 u25 25) u30 30)⟩⟩,⟨⟨(R u7 Z336 7),(R u102 (R u98 Z1951 98) 102),Z3545,(R u7 Z336 7)⟩,⟨(R Z675 u30 30),Z2316,Z3876,(R Z675 u30 30)⟩,⟨Z1054,Z2608,Z5248,Z1054⟩,⟨(R u126 Z1542 126),(R u121 Z3046 121),Z5817,(R u126 Z1542 126)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2019 71),Z3615,(R u65 Z424 65)⟩,⟨(R u71 Z733 71),(R u126 Z2377 126),Z5015,(R u71 Z733 71)⟩,⟨Z1128,(R (R Z2717 u84 84) u120 120),Z5299,Z1128⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z5860 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u102 (R u98 Z1749 98) 102),(R u127 (R u126 Z3291 126) 127),(R Z6891 u28 28)⟩,⟨(R u76 Z595 76),Z2143,Z3760,(R u76 Z595 76)⟩,⟨Z800,(R Z2477 u64 64),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),Z800⟩,⟨(R u121 Z1280 121),(R u126 Z2816 126),Z5632,(R u121 Z1280 121)⟩⟩,⟨⟨(R u102 Z289 102),Z1828,Z3445,(R Z7739 u28 28)⟩,⟨(R Z646 u69 69),Z2254,Z3854,(R Z646 u69 69)⟩,⟨(R Z887 u20 20),(R u121 Z2542 121),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),(R Z887 u20 20)⟩,⟨Z1484,(R u121 Z2953 121),(R (R Z5765 u56 56) u120 120),Z1484⟩⟩,⟨⟨(R u71 Z362 71),(R u102 (R u98 Z1957 98) 102),Z3566,(R u71 Z362 71)⟩,⟨Z684,Z2336,Z3881,Z684⟩,⟨(R Z1070 u69 69),Z2665,Z5269,(R Z1070 u69 69)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5824,(R u27 Z1554 27)⟩⟩,⟨⟨(R u26 Z459 26),Z2048,Z3620,(R u26 Z459 26)⟩,⟨(R u71 Z742 71),(R u126 Z2386 126),Z5043,(R u71 Z742 71)⟩,⟨(R u71 Z1158 71),Z2726,Z5308,(R u71 Z1158 71)⟩,⟨Z1640,(R u126 Z3203 126),Z6086,Z1640⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R u102 (R u98 Z1756 98) 102),(R u126 Z3303 126),(R Z6999 u28 28)⟩,⟨Z599,(R (R Z2161 u34 34) u58 58),Z3778,Z599⟩,⟨Z808,Z2497,(R (R Z5121 u20 20) u84 84),Z808⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u127 Z2865 127),(R (R Z5647 u56 56) u120 120),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1871,Z3458,(R Z7761 u28 28)⟩,⟨Z652,(R u76 Z2281 76),Z3861,Z652⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 Z2551 121),Z5225,(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1496 u125 125),(R u121 Z2961 121),(R (R Z5771 u56 56) u120 120),(R Z1496 u125 125)⟩⟩,⟨⟨(R Z386 u68 68),(R u102 Z1966 102),Z3572,(R Z386 u68 68)⟩,⟨Z702,(R Z2346 u125 125),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),Z702⟩,⟨Z1077,Z2674,(R (R Z5274 u56 56) u120 120),Z1077⟩,⟨Z1582,Z3120,Z5833,Z1582⟩⟩,⟨⟨(R u76 Z477 76),(R u102 Z2071 102),Z3713,(R u76 Z477 76)⟩,⟨(R u71 Z751 71),(R u126 Z2393 126),(R (R Z5054 u56 56) u120 120),(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),(R Z2766 u125 125),Z5562,(R u71 Z1169 71)⟩,⟨Z1655,(R u127 Z3243 127),Z6334,Z1655⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u98 (R u65 Z1694 65) 98),(R u127 Z3255 127),(R Z6562 u28 28)⟩,⟨(R u76 Z575 76),(R u57 (R u43 Z2095 43) 57),Z3733,(R u76 Z575 76)⟩,⟨Z788,(R u127 Z2430 127),(R (R Z5068 u20 20) u84 84),Z788⟩,⟨Z1182,(R u62 Z2777 62),(R (R Z5574 u56 56) u120 120),Z1182⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z1797,Z3353,(R Z7253 u28 28)⟩,⟨Z628,(R u43 Z2243 43),Z3823,Z628⟩,⟨(R u65 Z849 65),Z2506,(R (R Z5150 u20 20) u84 84),(R u65 Z849 65)⟩,⟨(R u76 Z1439 76),(R u57 Z2942 57),Z5668,(R u76 Z1439 76)⟩⟩,⟨⟨(R u71 Z332 71),(R u102 Z1903 102),Z3519,(R u71 Z332 71)⟩,⟨Z659,(R u76 Z2288 76),Z3873,Z659⟩,⟨Z1032,(R Z2582 u58 58),Z5241,Z1032⟩,⟨(R u126 Z1535 126),(R u126 (R u121 Z2996 121) 126),(R (R Z5783 u56 56) u120 120),(R u126 Z1535 126)⟩⟩,⟨⟨(R u65 Z418 65),(R u71 Z2013 71),Z3593,(R u65 Z418 65)⟩,⟨(R u7 Z713 7),(R u62 Z2364 62),(R (R Z4976 u56 56) u120 120),(R u7 Z713 7)⟩,⟨(R Z1101 u30 30),(R Z2713 u120 120),Z5290,(R Z1101 u30 30)⟩,⟨(R u127 Z1595 127),(R u62 Z3181 62),Z5848,(R u127 Z1595 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1701 65),(R u127 (R Z3259 u125 125) 127),(R (R Z6844 u28 28) u68 68)⟩,⟨(R u76 Z591 76),(R u121 Z2128 121),Z3742,(R u76 Z591 76)⟩,⟨(R u76 Z797 76),(R u127 Z2443 127),(R (R Z5105 u20 20) u84 84),(R u76 Z797 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u126 (R u102 Z2806 102) 126),Z5611,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z1818,Z3415,Z7484⟩,⟨Z635,(R u43 Z2248 43),Z3837,Z635⟩,⟨Z864,(R u57 Z2518 57),(R (R Z5172 u20 20) u84 84),Z864⟩,⟨(R (R Z1470 u25 25) u30 30),(R u121 Z2949 121),Z5691,(R (R Z1470 u25 25) u30 30)⟩⟩,⟨⟨(R u7 Z337 7),(R u102 Z1952 102),Z3546,(R u7 Z337 7)⟩,⟨(R Z678 u30 30),Z2318,Z3877,(R Z678 u30 30)⟩,⟨Z1058,Z2646,Z5254,Z1058⟩,⟨(R u126 Z1546 126),(R u127 (R u121 Z3055 121) 127),Z5819,(R u126 Z1546 126)⟩⟩,⟨⟨(R u65 Z428 65),(R u71 Z2022 71),Z3616,(R u65 Z428 65)⟩,⟨(R u71 Z736 71),(R u126 Z2380 126),(R (R Z5033 u56 56) u120 120),(R u71 Z736 71)⟩,⟨(R u7 Z1132 7),(R (R Z2718 u84 84) u120 120),(R (R Z5300 u56 56) u120 120),(R u7 Z1132 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3200 126),(R (R Z5869 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u102 (R u98 Z1750 98) 102),(R u127 (R u126 Z3293 126) 127),(R Z6922 u28 28)⟩,⟨(R u76 (R Z596 u68 68) 76),Z2149,Z3762,(R u76 (R Z596 u68 68) 76)⟩,⟨(R u76 Z802 76),(R Z2480 u64 64),(R (R Z5117 u20 20) u84 84),(R u76 Z802 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u126 (R u102 Z2818 102) 126),(R (R Z5635 u56 56) u120 120),(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u102 Z291 102),Z1837,Z3446,(R Z7749 u28 28)⟩,⟨(R Z647 u69 69),Z2256,Z3858,(R Z647 u69 69)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2544 121),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90)⟩,⟨Z1485,(R u121 Z2955 121),Z5766,Z1485⟩⟩,⟨⟨(R u71 Z368 71),(R u102 Z1960 102),Z3568,(R u71 Z368 71)⟩,⟨Z699,(R Z2342 u125 125),(R (R Z4911 u20 20) u84 84),Z699⟩,⟨(R Z1072 u69 69),Z2666,Z5270,(R Z1072 u69 69)⟩,⟨(R u27 Z1558 27),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z5825 u56 56) u120 120),(R u27 Z1558 27)⟩⟩,⟨⟨(R Z462 u12 12),(R u102 Z2058 102),Z3707,(R Z462 u12 12)⟩,⟨(R u71 Z745 71),(R u126 (R u102 Z2388 102) 126),(R (R Z5044 u56 56) u120 120),(R u71 Z745 71)⟩,⟨(R u71 Z1163 71),Z2743,(R (R Z5310 u56 56) u120 120),(R u71 Z1163 71)⟩,⟨Z1643,(R u126 Z3204 126),Z6162,Z1643⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u102 (R u98 Z1757 98) 102),(R u126 Z3306 126),Z7032⟩,⟨Z603,Z2185,Z3780,Z603⟩,⟨(R u1 Z817 1),Z2498,(R (R Z5122 u20 20) u84 84),(R u1 Z817 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u127 Z2866 127),Z5648,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),(R u102 Z1898 102),Z3470,(R Z7763 u28 28)⟩,⟨Z653,(R u76 Z2284 76),Z3863,Z653⟩,⟨Z917,Z2556,Z5228,Z917⟩,⟨(R Z1497 u125 125),(R u121 Z2962 121),Z5772,(R Z1497 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R u102 (R u98 Z1969 98) 102),Z3574,(R u1 Z389 1)⟩,⟨Z703,(R u62 Z2351 62),Z4931,Z703⟩,⟨Z1088,Z2680,Z5275,Z1088⟩,⟨(R u127 Z1583 127),Z3123,(R (R Z5835 u56 56) u120 120),(R u127 Z1583 127)⟩⟩,⟨⟨(R u76 Z479 76),Z2074,Z3715,(R u76 Z479 76)⟩,⟨Z758,(R u126 (R u102 Z2394 102) 126),(R (R Z5059 u20 20) u84 84),Z758⟩,⟨(R u71 Z1171 71),(R Z2767 u125 125),(R (R Z5563 u56 56) u120 120),(R u71 Z1171 71)⟩,⟨Z1656,(R u127 Z3244 127),Z6342,Z1656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u98 (R u65 Z1695 65) 98),(R u127 Z3256 127),(R Z6563 u28 28)⟩,⟨(R u76 Z578 76),(R u121 Z2115 121),Z3735,(R u76 Z578 76)⟩,⟨(R u76 Z791 76),(R u127 Z2435 127),(R (R Z5069 u20 20) u84 84),(R u76 Z791 76)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u62 Z2781 62),(R (R Z5578 u56 56) u120 120),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z247,(R (R Z1813 u67 67) u107 107),Z3373,(R Z7255 u28 28)⟩,⟨Z629,(R u43 Z2244 43),Z3830,Z629⟩,⟨(R u65 Z854 65),Z2507,(R (R Z5153 u20 20) u84 84),(R u65 Z854 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u57 Z2943 57),(R (R Z5669 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u102 Z1905 102),Z3522,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z663,(R Z2289 u107 107),Z3874,Z663⟩,⟨(R Z1046 u5 5),(R (R Z2585 u34 34) u58 58),Z5243,(R Z1046 u5 5)⟩,⟨(R u126 Z1536 126),(R u126 (R u121 Z2997 121) 126),Z5784,(R u126 Z1536 126)⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2016 71),Z3595,(R u65 Z421 65)⟩,⟨(R u7 Z716 7),(R u62 Z2367 62),(R (R Z4988 u56 56) u120 120),(R u7 Z716 7)⟩,⟨Z1126,(R (R Z2714 u84 84) u120 120),Z5294,Z1126⟩,⟨(R Z1600 u91 91),(R u62 Z3182 62),(R (R Z5850 u56 56) u120 120),(R Z1600 u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u102 (R u98 Z1743 98) 102),(R u127 (R Z3260 u125 125) 127),(R (R Z6846 u28 28) u68 68)⟩,⟨(R u76 (R Z593 u68 68) 76),(R Z2131 u107 107),Z3758,(R u76 (R Z593 u68 68) 76)⟩,⟨Z798,(R Z2449 u107 107),(R (R Z5109 u20 20) u84 84),Z798⟩,⟨(R (R Z1233 u84 84) u120 120),(R u126 Z2807 126),(R (R Z5614 u56 56) u120 120),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨Z287,Z1824,Z3417,(R Z7529 u28 28)⟩,⟨Z641,(R u43 Z2250 43),Z3840,Z641⟩,⟨(R u26 Z873 26),(R u121 Z2535 121),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),(R u26 Z873 26)⟩,⟨(R (R Z1472 u25 25) u30 30),(R u121 Z2951 121),(R (R Z5702 u56 56) u120 120),(R (R Z1472 u25 25) u30 30)⟩⟩,⟨⟨(R u7 Z339 7),(R u102 Z1953 102),Z3563,(R u7 Z339 7)⟩,⟨Z679,Z2320,Z3878,Z679⟩,⟨Z1060,Z2660,(R (R Z5255 u56 56) u120 120),Z1060⟩,⟨(R Z1547 u90 90),Z3071,(R (R Z5820 u56 56) u120 120),(R Z1547 u90 90)⟩⟩,⟨⟨(R u65 Z431 65),(R u71 Z2023 71),Z3618,(R u65 Z431 65)⟩,⟨(R u71 Z739 71),(R u126 (R u102 Z2382 102) 126),Z5036,(R u71 Z739 71)⟩,⟨(R u7 Z1137 7),Z2719,(R (R Z5304 u56 56) u120 120),(R u7 Z1137 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3201 126),(R Z6014 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u98 Z1752 98),(R u127 (R u126 Z3294 126) 127),(R Z6936 u28 28)⟩,⟨(R u76 (R Z597 u68 68) 76),(R (R Z2157 u34 34) u58 58),Z3763,(R u76 (R Z597 u68 68) 76)⟩,⟨(R u76 Z803 76),Z2485,(R (R Z5119 u20 20) u84 84),(R u76 Z803 76)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2825,(R (R Z5640 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u102 Z292 102),Z1852,Z3454,(R Z7750 u28 28)⟩,⟨(R Z649 u69 69),Z2259,Z3859,(R Z649 u69 69)⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2548 121),(R (R (R (R Z5187 u20 20) u56 56) u84 84) u120 120),(R (R Z912 u84 84) u90 90)⟩,⟨Z1487,(R u121 Z2956 121),Z5768,Z1487⟩⟩,⟨⟨(R u71 Z369 71),(R u102 (R u98 Z1962 98) 102),Z3569,(R u71 Z369 71)⟩,⟨Z700,(R Z2344 u125 125),(R (R Z4914 u20 20) u84 84),Z700⟩,⟨(R Z1075 u69 69),Z2668,Z5271,(R Z1075 u69 69)⟩,⟨(R u27 Z1559 27),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5829 u56 56) u120 120),(R u27 Z1559 27)⟩⟩,⟨⟨(R u76 Z467 76),Z2061,Z3708,(R u76 Z467 76)⟩,⟨(R u71 Z746 71),(R u126 Z2390 126),(R (R Z5048 u56 56) u120 120),(R u71 Z746 71)⟩,⟨(R u71 Z1165 71),Z2757,(R (R Z5518 u56 56) u120 120),(R u71 Z1165 71)⟩,⟨Z1650,(R u126 Z3209 126),Z6218,Z1650⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u98 Z1762 98),Z3323,(R Z7058 u28 28)⟩,⟨Z609,(R u43 Z2207 43),Z3782,Z609⟩,⟨(R u1 Z821 1),Z2501,(R (R Z5123 u20 20) u84 84),(R u1 Z821 1)⟩,⟨(R u27 Z1358 27),(R u127 Z2868 127),Z5664,(R u27 Z1358 27)⟩⟩,⟨⟨(R u71 Z321 71),(R u102 Z1899 102),Z3471,Z7792⟩,⟨Z654,Z2285,Z3864,Z654⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2560,(R (R Z5232 u56 56) u120 120),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1498 u125 125),(R u121 Z2963 121),Z5775,(R Z1498 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R u102 Z1974 102),Z3579,(R u1 Z392 1)⟩,⟨Z704,(R u62 Z2354 62),Z4933,Z704⟩,⟨Z1089,Z2694,Z5285,Z1089⟩,⟨(R u127 Z1588 127),(R u62 (R u57 Z3129 57) 62),(R (R Z5840 u56 56) u120 120),(R u127 Z1588 127)⟩⟩,⟨⟨(R Z491 u90 90),Z2083,Z3716,(R Z491 u90 90)⟩,⟨Z774,Z2401,(R (R Z5063 u20 20) u84 84),Z774⟩,⟨(R u71 Z1172 71),(R Z2769 u125 125),Z5566,(R u71 Z1172 71)⟩,⟨Z1658,(R u127 Z3245 127),Z6386,Z1658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u65 Z1698 65),(R u127 Z3257 127),(R (R Z6841 u28 28) u68 68)⟩,⟨(R u76 Z585 76),(R u121 Z2117 121),Z3737,(R u76 Z585 76)⟩,⟨(R u76 Z795 76),(R u127 Z2437 127),(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R u76 Z795 76)⟩,⟨Z1210,(R u62 Z2790 62),Z5588,Z1210⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z1815 u67 67) u107 107),Z3375,(R Z7297 u28 28)⟩,⟨Z631,(R u43 Z2245 43),Z3833,Z631⟩,⟨(R u65 Z856 65),(R u57 Z2509 57),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),(R u65 Z856 65)⟩,⟨Z1447,(R u57 Z2945 57),Z5670,Z1447⟩⟩,⟨⟨(R u7 Z335 7),(R Z1923 u69 69),Z3531,(R u7 Z335 7)⟩,⟨Z665,Z2295,Z3875,Z665⟩,⟨Z1053,(R (R Z2586 u34 34) u58 58),(R (R Z5244 u56 56) u120 120),Z1053⟩,⟨(R u126 Z1541 126),(R u127 (R u121 Z3045 121) 127),(R (R Z5786 u56 56) u120 120),(R u126 Z1541 126)⟩⟩,⟨⟨(R u65 Z422 65),(R u71 Z2018 71),Z3614,(R u65 Z422 65)⟩,⟨(R u7 Z719 7),(R Z2370 u38 38),(R (R Z4999 u56 56) u120 120),(R u7 Z719 7)⟩,⟨Z1127,(R (R Z2715 u84 84) u120 120),(R (R Z5295 u56 56) u120 120),Z1127⟩,⟨Z1606,(R u62 Z3191 62),(R (R Z5857 u56 56) u120 120),Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u102 (R u98 Z1744 98) 102),(R u127 (R Z3261 u125 125) 127),(R Z6879 u68 68)⟩,⟨(R u76 (R Z594 u68 68) 76),Z2136,Z3759,(R u76 (R Z594 u68 68) 76)⟩,⟨Z799,Z2454,(R (R Z5111 u20 20) u84 84),Z799⟩,⟨(R u121 Z1279 121),(R u126 (R u102 Z2815 102) 126),(R (R Z5629 u56 56) u120 120),(R u121 Z1279 121)⟩⟩,⟨⟨(R u102 Z288 102),Z1825,Z3441,(R Z7595 u28 28)⟩,⟨Z644,Z2253,Z3841,Z644⟩,⟨(R u26 Z882 26),(R u121 Z2538 121),(R (R Z5179 u20 20) u84 84),(R u26 Z882 26)⟩,⟨Z1476,(R u121 Z2952 121),Z5761,Z1476⟩⟩,⟨⟨(R u7 Z342 7),(R u102 Z1954 102),Z3564,(R u7 Z342 7)⟩,⟨Z680,Z2334,Z3879,Z680⟩,⟨Z1067,Z2661,Z5256,Z1067⟩,⟨Z1553,(R (R (R Z3092 u58 58) u59 59) u64 64),Z5821,Z1553⟩⟩,⟨⟨Z440,Z2035,Z3619,Z440⟩,⟨(R u71 Z740 71),(R u126 Z2384 126),(R (R Z5039 u56 56) u120 120),(R u71 Z740 71)⟩,⟨(R u7 Z1141 7),Z2725,(R (R Z5307 u56 56) u120 120),(R u7 Z1141 7)⟩,⟨Z1637,(R u126 Z3202 126),(R Z6022 u68 68),Z1637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u102 (R u98 Z1755 98) 102),(R u126 Z3302 126),(R Z6997 u28 28)⟩,⟨(R u76 (R Z598 u68 68) 76),(R Z2159 u58 58),Z3776,(R u76 (R Z598 u68 68) 76)⟩,⟨Z804,Z2491,(R (R Z5120 u20 20) u84 84),Z804⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R u127 Z2862 127),(R (R Z5644 u56 56) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u102 Z293 102),(R u98 Z1858 98),Z3456,(R Z7752 u28 28)⟩,⟨(R Z651 u69 69),Z2280,Z3860,(R Z651 u69 69)⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2550 121),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1495 u125 125),(R u121 Z2957 121),Z5770,(R Z1495 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R u102 (R u98 Z1963 98) 102),Z3570,(R u71 Z370 71)⟩,⟨Z701,(R Z2345 u125 125),(R (R Z4917 u20 20) u84 84),Z701⟩,⟨Z1076,Z2669,Z5273,Z1076⟩,⟨Z1581,Z3118,(R (R Z5832 u56 56) u120 120),Z1581⟩⟩,⟨⟨(R u76 Z470 76),(R u102 Z2067 102),Z3710,(R u76 Z470 76)⟩,⟨(R u71 Z749 71),(R u126 (R u102 Z2391 102) 126),(R (R Z5051 u56 56) u120 120),(R u71 Z749 71)⟩,⟨(R u71 Z1167 71),Z2758,(R (R Z5548 u56 56) u120 120),(R u71 Z1167 71)⟩,⟨Z1654,(R u126 (R Z3210 u125 125) 126),Z6226,Z1654⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z1765,Z3333,(R Z7072 u28 28)⟩,⟨(R Z620 u5 5),(R (R u43 Z2210 43) u59 59),Z3783,(R Z620 u5 5)⟩,⟨(R u1 Z823 1),Z2503,(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),(R u1 Z823 1)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u127 Z2869 127),Z5665,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z322 71),(R u102 Z1900 102),Z3472,(R u71 Z322 71)⟩,⟨Z656,(R u76 Z2286 76),Z3866,Z656⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2567,Z5237,(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1499 u125 125),(R (R u121 Z2964 121) u125 125),(R (R Z5776 u56 56) u120 120),(R Z1499 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R u71 Z2007 71),Z3589,(R u1 Z398 1)⟩,⟨(R u7 Z707 7),(R u62 Z2358 62),(R (R Z4934 u56 56) u120 120),(R u7 Z707 7)⟩,⟨Z1092,Z2700,Z5288,Z1092⟩,⟨(R u127 Z1589 127),(R u62 (R u57 Z3130 57) 62),(R (R Z5844 u56 56) u120 120),(R u127 Z1589 127)⟩⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R u57 (R u43 Z2086 43) 57),Z3718,(R u43 (R u27 Z512 27) 43)⟩,⟨(R Z779 u12 12),(R u43 Z2402 43),(R (R Z5066 u20 20) u84 84),(R Z779 u12 12)⟩,⟨(R u71 Z1174 71),(R Z2770 u125 125),(R (R Z5569 u56 56) u120 120),(R u71 Z1174 71)⟩,⟨(R u1 Z1678 1),(R u127 Z3247 127),(R Z6554 u28 28),(R u1 Z1678 1)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12907 ok12907)
