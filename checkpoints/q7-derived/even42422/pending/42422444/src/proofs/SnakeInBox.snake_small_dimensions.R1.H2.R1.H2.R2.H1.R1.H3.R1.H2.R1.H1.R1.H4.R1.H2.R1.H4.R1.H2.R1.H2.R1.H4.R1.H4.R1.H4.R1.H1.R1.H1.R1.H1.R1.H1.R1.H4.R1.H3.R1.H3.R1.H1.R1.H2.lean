import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s30951 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159514787892) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 983080) (lf 14966579355) (lf 14966579355)) (node (lf 14027399305) (lf 7674512142180183867400) (lf 14027399305) (lf 14027399305)) (lf 7986798679)) (node (node (lf 81000834017453136398098442) (lf 1026937269984591883) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 2751782921) (lf 981896874993221684) (lf 2751782921) (lf 2751782921)) (node (lf 5436448785) (lf 7674512144379207122956) (lf 5436448785) (lf 5436448785)) (lf 3309861)) (node (node (lf 12013723795) (lf 119856968712216) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 128655343566906) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 999917874464931860) (lf 1826911) (lf 1826911)) (lf 3490135)) (node (node (lf 119309428072601) (lf 1026906485001322524) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015844126878) (lf 1026937271326900308) (lf 105015844126878) (lf 105015844126878)) (node (lf 1621361843396968520) (lf 118759605190694) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 1035911486507892760))) (node (node (node (lf 1597579) (lf 425995) (lf 1597579) (lf 1597579)) (node (lf 725166411895472272) (lf 837764092986343468) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129207314784459) (lf 7305631303900850290696) (lf 129207314784459) (lf 129207314784459)) (lf 3252619)) (node (node (lf 1187979) (lf 14630838362) (lf 1187979) (lf 1187979)) (node (lf 59926403964941) (lf 1035953265466703924) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916739) (lf 7453205258689818394636) (lf 14295916739) (lf 14295916739)) (lf 3211569)) (node (node (lf 86321931657363) (lf 85769960357916) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015777091751) (lf 125352379449408) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 999917874599149590) (lf 6913040483) (lf 6913040483)) (lf 3228009)) (node (node (lf 102815008792731) (lf 116553870114856) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 1026940569861783642) (lf 15235342531) (lf 15235342531)) (node (lf 7315693645) (lf 122058139484202) (lf 7315693645) (lf 7315693645)) (lf 954848892238331932))) (node (node (node (lf 1237127) (lf 981886979388424203) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 954857687056285740) (lf 1351717) (lf 1351717)) (node (lf 12249124504285601153036) (lf 828759097586614280) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3195149)) (node (node (lf 1140957193) (lf 1138808) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8486403093894271664182) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672326) (lf 7674737324360576057356) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277119)) (node (node (lf 84023517546408279848181766) (lf 819740899860201500) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 8634112164368642523208) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789605) (lf 7305658338692754096160) (lf 15369789605) (lf 15369789605)) (lf 3375481)) (node (node (lf 15944730714125) (lf 524328) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554316994) (lf 720650715424620552) (lf 125358554316994) (lf 125358554316994)) (node (lf 16040911023) (lf 118760007991358) (lf 16040911023) (lf 16040911023)) (lf 109960491499560))) (node (node (node (lf 109960827576454) (lf 981894678989979720) (lf 109960827576454) (lf 109960827576454)) (node (lf 88859811120682653817520134) (lf 100061329932340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731143) (lf 7674755336560062316552) (lf 7449731143) (lf 7449731143)) (lf 3227927)) (node (node (lf 14026940553) (lf 10200973336) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 828750302298767380) (lf 122610245001371) (lf 122610245001371)) (lf 3195211)) (node (node (lf 88520954929301) (lf 8412634117704157593628) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550815898) (lf 8634103159368411021388) (lf 12550815898) (lf 12550815898)) (node (lf 1108016365720846534) (lf 828753601907441700) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 85770966892555)) (node (node (lf 2214846491) (lf 1053958868151468072) (lf 2214846491) (lf 2214846491)) (node (lf 8486430125394151096454) (lf 5903588682303826657288) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 111830139851395718072385586) (lf 972891882009526342) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94561490010123)))) (node (node (node (node (lf 155659) (lf 9060401204) (lf 155659) (lf 155659)) (node (lf 8191210140627843104918) (lf 918828887084269612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (lf 206716307161204)) (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670217) (lf 13690830900) (lf 3288670217) (lf 3288670217)) (node (lf 14027448521) (lf 7305586270103599759372) (lf 14027448521) (lf 14027448521)) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 10201530392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 954875276826345536) (lf 12550824083) (lf 12550824083)) (node (lf 14967062734) (lf 6494001593950499291158) (lf 14967062734) (lf 14967062734)) (lf 3490139)) (node (node (lf 7969822190145161576596) (lf 128653330300956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223028272) (lf 1053958869091172436) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 7453376409769309945894) (lf 61030076604459) (lf 61030076604459)) (lf 774704900767711243))) (node (node (node (lf 873787397950750854) (lf 900819990092513334) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 88521290481808) (lf 11543248940) (lf 88521290481808) (lf 88521290481808)) (node (lf 8043708269824413548682) (lf 8191075019440519381000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3350935)) (node (node (lf 1695889) (lf 125353386246244) (lf 1695889) (lf 1695889)) (node (lf 59926403915789) (lf 128650914381876) (lf 59926403915789) (lf 59926403915789)) (node (lf 981901281160872082) (lf 6494001588452941152268) (lf 981901281160872082) (lf 981901281160872082)) (lf 3375413)) (node (node (lf 85772108734610) (lf 774704905868115996) (lf 85772108734610) (lf 85772108734610)) (node (lf 135802102669479) (lf 983104) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504023779) (lf 7305631313796454940698) (lf 15504023779) (lf 15504023779)) (lf 3162479)) (node (node (lf 120409073885339) (lf 900819985864507432) (lf 120409073885339) (lf 120409073885339)) (node (lf 14295834819) (lf 128657491050586) (lf 14295834819) (lf 14295834819)) (node (lf 1957999) (lf 122060286967850) (lf 1957999) (lf 1957999)) (lf 1026906483658555403))) (node (node (node (lf 40133852209157) (lf 12483354682) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894308389) (lf 8634058105779951190060) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980237) (lf 972874285662470152) (lf 13758980237) (lf 13758980237)) (lf 3326221)) (node (node (lf 2214731785) (lf 7822122132363240767512) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 8633995060882726027318) (lf 3154468903) (lf 3154468903)) (node (lf 14564360392) (lf 828744804740546580) (lf 14564360392) (lf 14564360392)) (lf 3408193)) (node (node (lf 100615985504407) (lf 102265050841116) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515702) (lf 13422755912) (lf 1515702) (lf 1515702)) (node (lf 7449927751) (lf 7305703374689027883040) (lf 7449927751) (lf 7449927751)) (lf 3506553)) (node (node (lf 10478164980977407000588) (lf 1035937872303685672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47834058006599) (lf 101164466003980) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958065) (lf 118760544862278) (lf 1958065) (lf 1958065)) (lf 116557561364520))) (node (node (node (lf 106507) (lf 109960223457352) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 12482723892) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 999917873659625480) (lf 14966989007) (lf 14966989007)) (lf 3162395)) (node (node (lf 7674638256168252833928) (lf 954846689523925016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 109963645616186) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060489179290) (lf 7674566191972782178324) (lf 122060489179290) (lf 122060489179290)) (lf 3457357)) (node (node (lf 101715631349911) (lf 8412670146501176623132) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244527) (lf 1053954471044661324) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108016365720617126) (lf 118759605174308) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 702645114081869848)) (node (node (lf 2080595991) (lf 126450683002920) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 7453115184498247565320) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 999917878088810570) (lf 1859795) (lf 1859795)) (lf 954857684640038923)))) (node (node (node (node (lf 548883) (lf 125353386082356) (lf 548883) (lf 548883)) (node (lf 2214830097) (lf 1053936877918650412) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 972859992011096072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007725)) (node (node (lf 918828892453707914) (lf 1106006) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90067113590792198824411146) (lf 116556286296116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399313) (lf 7305604284502109274124) (lf 14027399313) (lf 14027399313)) (lf 3195179)) (node (node (lf 29139004497941) (lf 837755296490520604) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716796102272647188) (lf 981901273039798336) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14966964382) (lf 891813891356016662) (lf 14966964382) (lf 14966964382)) (lf 3440993)) (node (node (lf 1269787) (lf 837764092583575592) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 14630469718) (lf 1597507) (lf 1597507)) (node (lf 130857656139978) (lf 8781559997477323096102) (lf 130857656139978) (lf 130857656139978)) (lf 819740897712504843))) (node (node (node (lf 1409392645) (lf 981884780365135883) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 7822338316140471222316) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478159274122) (lf 828753600028393480) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3383707)) (node (node (lf 1302663) (lf 126452897874022) (lf 1302663) (lf 1302663)) (node (lf 11068532859376786243596) (lf 8412553067204515938358) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1531287651155091476) (lf 909804095509184524) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 3506485)) (node (node (lf 1237015) (lf 954848888547082268) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 8486457146985404858440) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772475619) (lf 828753601236353050) (lf 15772475619) (lf 15772475619)) (lf 3309935)) (node (node (lf 120409073868947) (lf 1035927976698888232) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674947) (lf 126459138850916) (lf 15369674947) (lf 15369674947)) (node (lf 13503516619794991923246) (lf 118759605272624) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1053928084040663068))) (node (node (node (lf 79790579942186610048679940) (lf 9060401216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11544076450) (lf 1026915281094344748) (lf 11544076450) (lf 11544076450)) (node (lf 5436465227) (lf 909828288926007304) (lf 5436465227) (lf 5436465227)) (lf 3260687)) (node (node (lf 5436088337) (lf 85772107743256) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 7010456383720266088468) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 819738705199775878) (lf 85769960554524) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638576050203) (lf 954875279242330188) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 936849888300892192) (lf 61029808136231) (lf 61029808136231)) (lf 3375485)) (node (node (lf 86322065875085) (lf 954875276826345512) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 999880489391865876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007735) (lf 118761215950928) (lf 1007735) (lf 1007735)) (lf 125353654517800))) (node (node (node (lf 1155211) (lf 112159246434380) (lf 1155211) (lf 1155211)) (node (lf 1035927981061849222) (lf 8053588020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 6051198665889813790732) (lf 16040714443) (lf 16040714443)) (lf 3293467)) (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (node (lf 11879702701) (lf 112162668904506) (lf 11879702701) (lf 11879702701)) (node (lf 6241869909) (lf 828753600833699860) (lf 6241869909) (lf 6241869909)) (lf 3244369)) (node (node (lf 119309428007063) (lf 116558702215196) (lf 119309428007063) (lf 119309428007063)) (node (lf 96111964126363120197550110) (lf 1035944469373567060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040425) (lf 7010555472807673069606) (lf 6913040425) (lf 6913040425)) (lf 900803497418096664)) (node (node (lf 6375596055) (lf 1053967664244621352) (lf 6375596055) (lf 6375596055)) (node (lf 5436416009) (lf 5534689829625983565832) (lf 5436416009) (lf 5436416009)) (lf 991349) (lf 100059182432267)))) (node (node (node (node (lf 1335431) (lf 128651921014836) (lf 1335431) (lf 1335431)) (node (lf 4362346513) (lf 8412535047308448284716) (lf 4362346513) (lf 4362346513)) (node (lf 120410416455883) (lf 6125039683181291503624) (lf 120410416455883) (lf 120410416455883)) (lf 3162371)) (node (node (lf 385055) (lf 1035947770391609434) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 704564) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 720652909012058124) (lf 6107603027) (lf 6107603027)) (lf 3326251)) (node (node (lf 46731190509573) (lf 954848888546983964) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503578662) (lf 14227767360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520355475488) (lf 8191210135125922136086) (lf 193520355475488) (lf 193520355475488)) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 94566053412904) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1728707) (lf 126451891093590) (lf 1728707) (lf 1728707)) (node (lf 130857656139978) (lf 891809487940616234) (lf 130857656139978) (lf 130857656139978)) (lf 918820090991050763))) (node (node (node (lf 188423) (lf 918836583665713163) (lf 188423) (lf 188423)) (node (lf 15235063971) (lf 918828890037256236) (lf 15235063971) (lf 15235063971)) (node (lf 51132458688525) (lf 972868788104249352) (lf 51132458688525) (lf 51132458688525)) (lf 3260681)) (node (node (lf 1695903) (lf 15704612970) (lf 1695903) (lf 1695903)) (node (lf 11812577420) (lf 100061330014262) (lf 11812577420) (lf 11812577420)) (node (lf 118761551708308) (lf 118759604977676) (lf 118761551708308) (lf 118761551708308)) (lf 3391803)) (node (node (lf 47830836371475) (lf 85769960456220) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 119860189937736) (lf 135801968320663) (lf 135801968320663)) (node (lf 15772442787) (lf 999917874867585050) (lf 15772442787) (lf 15772442787)) (lf 3391859)) (node (node (lf 8043618172539877081226) (lf 102262634922024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369674957) (lf 1053968764695822438) (lf 15369674957) (lf 15369674957)) (node (lf 16040943847) (lf 972891880533131312) (lf 16040943847) (lf 16040943847)) (lf 3489988619))) (node (node (node (lf 79791760605869320014209030) (lf 524299) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15302230181) (lf 128654404042796) (lf 15302230181) (lf 15302230181)) (node (lf 5302214727) (lf 8191210127429340741640) (lf 5302214727) (lf 5302214727)) (lf 3195157)) (node (node (lf 11879456909) (lf 774702702281457688) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 119858981978166) (lf 16040468655) (lf 16040468655)) (node (lf 104576584825608357357895706) (lf 972862191839690772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260743)) (node (node (lf 18143619768341) (lf 900805695434719260) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 8634058123372137234508) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805726941383) (lf 972886381901168672) (lf 135805726941383) (lf 135805726941383)) (lf 3473789)) (node (node (lf 87971467575436) (lf 13690830888) (lf 87971467575436) (lf 87971467575436)) (node (lf 127007083520195) (lf 14497022075) (lf 127007083520195) (lf 127007083520195)) (node (lf 1007699) (lf 7674737351848366751806) (lf 1007699) (lf 1007699)) (lf 9060679720))) (node (node (node (lf 42334217805837) (lf 1026932871938015243) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 109959216431156) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 828743704692031500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3490077)) (node (node (lf 10403094675) (lf 8486457120597125791768) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 12482953274) (lf 3691421747) (lf 3691421747)) (node (lf 761885) (lf 7674737328758622568468) (lf 761885) (lf 761885)) (lf 3424597)) (node (node (lf 119307280490633) (lf 8412697168098940895260) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911309471) (lf 8412697198885266473044) (lf 105015911309471) (lf 105015911309471)) (node (lf 8121000009) (lf 855785095410728998) (lf 8121000009) (lf 8121000009)) (lf 954846693215076376)) (node (node (lf 12819112095) (lf 126451891093544) (lf 12819112095) (lf 12819112095)) (node (lf 119311039013063) (lf 6493920521460625080328) (lf 119311039013063) (lf 119311039013063)) (lf 2023543) (lf 9328656436))))) (node (node (node (node (node (lf 155653) (lf 116557292929076) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 819749693805723692) (lf 12819095703) (lf 12819095703)) (node (lf 14564270217) (lf 972858892499451912) (lf 14564270217) (lf 14564270217)) (lf 7986667575)) (node (node (lf 95118293082253) (lf 1026937272601968724) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 1026932871938015284) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396576851988690042896) (lf 972858892767887372) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162407)) (node (node (lf 14161207443) (lf 125354526933016) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 12483231802) (lf 12282388643) (lf 12282388643)) (node (lf 6376087639) (lf 828750302432985110) (lf 6376087639) (lf 6376087639)) (lf 3359067)) (node (node (lf 119309428007049) (lf 125354795368476) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015575691422) (lf 125358553464916) (lf 105015575691422) (lf 105015575691422)) (node (lf 1621351947657871400) (lf 999900283486847014) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 1053925885017407512))) (node (node (node (lf 1335443) (lf 1138740) (lf 1335443) (lf 1335443)) (node (lf 725166411895472272) (lf 102266124582956) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416439491) (lf 7453205256490795139080) (lf 120410416439491) (lf 120410416439491)) (lf 3260675)) (node (node (lf 1187975) (lf 1035953267681312868) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 125352379449396) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 7674566187574735667212) (lf 14295916691) (lf 14295916691)) (lf 3244337)) (node (node (lf 117108257235091) (lf 10469310492) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091735) (lf 15301640256) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181475939) (lf 720660605593452570) (lf 7181475939) (lf 7181475939)) (lf 3359083)) (node (node (lf 120407194837147) (lf 8053489704) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 125358956118106) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 936857579513495594) (lf 7315693613) (lf 7315693613)) (lf 85771235803164))) (node (node (node (lf 1368199) (lf 1026922976333217803) (lf 1368199) (lf 1368199)) (node (lf 29140078338083) (lf 116559775957036) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124504285802504204) (lf 7305703361494888349704) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 3244301)) (node (node (lf 2214731789) (lf 702645107438092312) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672278) (lf 972886380558991372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309887)) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 1035937873511891016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369781412) (lf 8191102054232423186464) (lf 15369781412) (lf 15369781412)) (lf 3408249)) (node (node (lf 18143888187405) (lf 918844280247222312) (lf 18143888187405) (lf 18143888187405)) (node (lf 125358554317000) (lf 666609718516678668) (lf 125358554317000) (lf 125358554317000)) (node (lf 131407411994831) (lf 999903583229689918) (lf 131407411994831) (lf 131407411994831)) (lf 112155286634507))) (node (node (node (lf 109961364447366) (lf 981894679258415176) (lf 109961364447366) (lf 109961364447366)) (node (lf 88859811120685952419553286) (lf 981884780365135924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 972888579313844232) (lf 7449862223) (lf 7449862223)) (lf 3277079)) (node (node (lf 11879587985) (lf 100065759117336) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 12214796342) (lf 35737416622125) (lf 35737416622125)) (node (lf 120410684874907) (lf 7010483405318030360596) (lf 120410684874907) (lf 120410684874907)) (lf 3260747)) (node (node (lf 84122774184073) (lf 918820093944234012) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454618) (lf 1026932873280389196) (lf 104466155454618) (lf 104466155454618)) (node (lf 1108016365720846502) (lf 7674593222366639472676) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102263641554955)) (node (node (lf 2214846487) (lf 116556286296104) (lf 2214846487) (lf 2214846487)) (node (lf 1035937878814244998) (lf 6124949611188743929864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023651) (lf 8781587036667273412678) (lf 2023651) (lf 2023651)) (lf 819749693805658123)))) (node (node (node (node (lf 286731) (lf 119855827861556) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 94563771777068) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 6493929528659879837704) (lf 50033081294923) (lf 50033081294923)) (lf 1007723)) (node (node (lf 774704907479523466) (lf 14227767307) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 25841543503907) (lf 116554004594740) (lf 25841543503907) (lf 25841543503907)) (node (lf 14027432137) (lf 693631311247785996) (lf 14027432137) (lf 14027432137)) (lf 3309863)) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 1026932871938015296) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610177917086) (lf 828753600967917590) (lf 122610177917086) (lf 122610177917086)) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 10469965852) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223028256) (lf 128657088397396) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176133265261609034) (lf 7674737338654227218470) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 85770967089180))) (node (node (node (lf 872488965) (lf 918834384642424843) (lf 872488965) (lf 872488965)) (node (lf 88521156264080) (lf 8486403088396713525292) (lf 88521156264080) (lf 88521156264080)) (node (lf 8634004080183119200394) (lf 8781370829800298774536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3416479)) (node (node (lf 1302667) (lf 15301927012) (lf 1302667) (lf 1302667)) (node (lf 11068262641749675245580) (lf 15704342580) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 828753600296828940) (lf 1744981) (lf 1744981)) (lf 3391797)) (node (node (lf 116558434312338) (lf 94568469331996) (lf 116558434312338) (lf 116558434312338)) (node (lf 135802102669463) (lf 8486421118188385828936) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772459235) (lf 7453205266386399789082) (lf 15772459235) (lf 15772459235)) (lf 3211631)) (node (node (lf 102815008776339) (lf 918834384642424872) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369576643) (lf 14630715482) (lf 15369576643) (lf 15369576643)) (node (lf 61030076833839) (lf 855785096081817648) (lf 61030076833839) (lf 61030076833839)) (lf 1026906486276390940))) (node (node (node (lf 22541666230281) (lf 12482723851) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894341157) (lf 981879284820557868) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432077) (lf 8191147077034557440008) (lf 14027432077) (lf 14027432077)) (lf 3162383)) (node (node (lf 3288473609) (lf 8043483061248158040088) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 14564360344) (lf 972859992816402452) (lf 14564360344) (lf 14564360344)) (lf 3440961)) (node (node (lf 100615985488019) (lf 900805692213428252) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416630936) (lf 8412670172889455689804) (lf 12416630936) (lf 12416630936)) (node (lf 7449927719) (lf 855785095008075808) (lf 7449927719) (lf 7449927719)) (lf 3539321)) (node (node (lf 10478164982626875768844) (lf 1053952271081603112) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630687899719) (lf 118756652048396) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040730801) (lf 1071965575314260038) (lf 16040730801) (lf 16040730801)) (lf 119852807553035))) (node (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 127005875364007) (lf 112155286831156) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 5534689831825006821388) (lf 16040730831) (lf 16040730831)) (lf 3195163)) (node (node (lf 1204243) (lf 83570937298968) (lf 1204243) (lf 1204243)) (node (lf 91880723694654925561987088) (lf 7822338323837052616762) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410617757850) (lf 972865490374623252) (lf 120410617757850) (lf 120410617757850)) (lf 3490125)) (node (node (lf 119307817394327) (lf 8486457122796149047324) (lf 119307817394327) (lf 119307817394327)) (node (lf 35738356244511) (lf 128656551526476) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870067985174806694) (lf 7674737337554715590692) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83571943735320)) (node (node (lf 4228112411) (lf 704552) (lf 4228112411) (lf 4228112411)) (node (lf 5436416071) (lf 7674476113383164837896) (lf 5436416071) (lf 5436416071)) (node (lf 1859763) (lf 999917878491463760) (lf 1859763) (lf 1859763)) (lf 981879282806915083)))) (node (node (node (node (lf 548899) (lf 125351036878859) (lf 548899) (lf 548899)) (node (lf 4362346525) (lf 94566053478444) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 5903651732698609958920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1007709)) (node (node (lf 253969) (lf 1026940570868416602) (lf 253969) (lf 253969)) (node (lf 90068884478223274941366282) (lf 14227767348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 941365585509941392) (lf 7453178237092054122508) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244331)) (node (node (lf 46731190542357) (lf 85766202261532) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460461588500) (lf 1026937269984591936) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610177917086) (lf 909828289865531414) (lf 122610177917086) (lf 122610177917086)) (lf 3490145)) (node (node (lf 50031738724379) (lf 94562295316520) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 1035953265466703958) (lf 5033746499) (lf 5033746499)) (node (lf 15973834978) (lf 972891879862042662) (lf 15973834978) (lf 15973834978)) (lf 837755296490422283))) (node (node (node (lf 2483200005) (lf 1026920777309929483) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 8043699245025388494892) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 7010510420318724866056) (lf 1679437) (lf 1679437)) (lf 3178761)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 7305703363693911605260) (lf 14564368595) (lf 14564368595)) (lf 3522869)) (node (node (lf 30238650343447) (lf 981870486713958428) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 954873080219074632) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 855785094605422618) (lf 15504007363) (lf 15504007363)) (lf 3342703)) (node (node (lf 6862900449933387776138) (lf 1053942375476805672) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14295867593) (lf 1053967665184194660) (lf 14295867593) (lf 14295867593)) (node (lf 1648378493627121710) (lf 999900284157935664) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 85770967646236))) (node (node (node (lf 79791760533807327459983364) (lf 125353386082368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125355869642914) (lf 125355869110316) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 936849886690279432) (lf 5436465223) (lf 5436465223)) (lf 3293455)) (node (node (lf 5436219409) (lf 819738698689347608) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 981884780365398070) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 7305604288900155785236) (lf 52232909840411) (lf 52232909840411)) (lf 3162439)) (node (node (lf 819742003801809030) (lf 10469507100) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11585104751532957909034) (lf 116561923440716) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407143526599) (lf 118759605141536) (lf 131407143526599) (lf 131407143526599)) (lf 3391869)) (node (node (lf 88521223348365) (lf 1026932871938015272) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848774) (lf 101166076616740) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 122060287705182) (lf 974947) (lf 974947)) (lf 126452897726504))) (node (node (node (lf 1269899) (lf 112155958018059) (lf 1269899) (lf 1269899)) (node (lf 1035927981531652230) (lf 524340) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972615) (lf 6124985642184786214924) (lf 14966972615) (lf 14966972615)) (lf 3326235)) (node (node (lf 5570207763) (lf 112160387203096) (lf 5570207763) (lf 5570207763)) (node (lf 11879686289) (lf 8486457139288823463994) (lf 11879686289) (lf 11879686289)) (node (lf 6241869901) (lf 855785094202769428) (lf 6241869901) (lf 6241869901)) (lf 3342673)) (node (node (lf 101715631349909) (lf 981870486714236956) (lf 101715631349909) (lf 101715631349909)) (node (lf 11732417495893667069982) (lf 1053958868151484500) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8121016393) (lf 7305703377987562766374) (lf 8121016393) (lf 8121016393)) (lf 900803497686532120)) (node (node (lf 6375858207) (lf 125352379449384) (lf 6375858207) (lf 6375858207)) (node (lf 14027399367) (lf 5682263782215928414216) (lf 14027399367) (lf 14027399367)) (lf 958565) (lf 102258474123275)))) (node (node (node (node (lf 1597575) (lf 128652189450292) (lf 1597575) (lf 1597575)) (node (lf 87045020344130017658339344) (lf 8633895976193365557292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129206509478091) (lf 720650709988802568) (lf 129206509478091) (lf 129206509478091)) (lf 3187075)) (node (node (lf 647199) (lf 1053962168901124186) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 1053962166686400564) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 828750301761896460) (lf 6107619411) (lf 6107619411)) (lf 3391789)) (node (node (lf 46732801187861) (lf 1026906483658653724) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091763) (lf 8053768256) (lf 105015777091763) (lf 105015777091763)) (node (lf 1585318752055590944) (lf 7674737329858134196246) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3506533)) (node (node (lf 85232590831888008332066826) (lf 11543085096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1859779) (lf 15435874390) (lf 1859779) (lf 1859779)) (node (lf 7315742821) (lf 104465953177642) (lf 7315742821) (lf 7315742821)) (lf 918820095219302428))) (node (node (node (lf 319495) (lf 918836587893719098) (lf 319495) (lf 319495)) (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710733) (lf 8191102041038283653128) (lf 59928551710733) (lf 59928551710733)) (lf 3293449)) (node (node (lf 1695919) (lf 983047) (lf 1695919) (lf 1695919)) (node (lf 11611177100) (lf 981884780365217846) (lf 11611177100) (lf 11611177100)) (node (lf 47834326425623) (lf 7305766414088694906892) (lf 47834326425623) (lf 47834326425623)) (lf 3440955)) (node (node (lf 47832447049751) (lf 10469408796) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 8486529204579442917448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 7305649331493499338784) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 1286173) (lf 12482723880) (lf 1286173) (lf 1286173)) (node (lf 116561924391106) (lf 128658296356966) (lf 116561924391106) (lf 116561924391106)) (node (lf 16040943823) (lf 891817192172601406) (lf 16040943823) (lf 16040943823)) (lf 9328558120))) (node (node (node (lf 110511187435657) (lf 918844284206678088) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239724199971) (lf 11543707692) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 7674737322161552801800) (lf 6375989323) (lf 6375989323)) (lf 3227925)) (node (node (lf 14026940557) (lf 900803493190074392) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 8634103147273783115830) (lf 12819226791) (lf 12819226791)) (node (lf 104576584816600607743361050) (lf 8781343814799604269076) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293511)) (node (node (lf 13745439023113) (lf 109961632350236) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752216242) (lf 981896877006602316) (lf 12752216242) (lf 12752216242)) (node (lf 135805726941351) (lf 8191246169420499304480) (lf 135805726941351) (lf 135805726941351)) (lf 3506557)) (node (node (lf 86321998758028) (lf 116554004594728) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007486189767) (lf 5460866824533992112136) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007667) (lf 999917877283504190) (lf 1007667) (lf 1007667)) (lf 1105960))) (node (node (node (lf 80999653353768227677749252) (lf 112159515148364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2751782949) (lf 13422362676) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 7010429357724455305228) (lf 1712209) (lf 1712209)) (lf 3522845)) (node (node (lf 12013707411) (lf 954846691940007960) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 6241820749) (lf 972886381095862292) (lf 6241820749) (lf 6241820749)) (lf 3490133)) (node (node (lf 119309428007061) (lf 981870488727535644) (lf 119309428007061) (lf 119309428007061)) (node (lf 860289795624386718) (lf 981901275053113428) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120999977) (lf 891813892429758502) (lf 8120999977) (lf 8120999977)) (lf 83571944112152)) (node (node (lf 14966595743) (lf 15435874344) (lf 14966595743) (lf 14966595743)) (node (lf 114912455614601) (lf 828743704423596040) (lf 114912455614601) (lf 114912455614601)) (lf 8121147495) (lf 109960223064116))))) (node (node (node (node (node (lf 286725) (lf 116553870114827) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 94562295382060) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013001) (lf 8191020976244990836744) (lf 119311039013001) (lf 119311039013001)) (lf 16577781943)) (node (node (lf 112710479126669) (lf 1035944471856726100) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288670245) (lf 1053954470104891444) (lf 3288670245) (lf 3288670245)) (node (lf 114912858317001) (lf 8191020978444014092300) (lf 114912858317001) (lf 114912858317001)) (lf 3211559)) (node (node (lf 12013756563) (lf 126454038577176) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 109959216431168) (lf 12282388627) (lf 12282388627)) (node (lf 6376054815) (lf 7305631311597431685142) (lf 6376054815) (lf 6376054815)) (lf 3391835)) (node (node (lf 6789122479188201341064) (lf 126454307012636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 860289795624386718) (lf 1035944470581657684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925227) (lf 1071957877524906022) (lf 1925227) (lf 1925227)) (lf 10201653272))) (node (node (node (lf 1597587) (lf 837769590141796363) (lf 1597587) (lf 1597587)) (node (lf 88521290514584) (lf 1026915279751872556) (lf 88521290514584) (lf 88521290514584)) (node (lf 129207314800843) (lf 7674566185375712411656) (lf 129207314800843) (lf 129207314800843)) (lf 3293443)) (node (node (lf 1302673) (lf 1035953267949748324) (lf 1302673) (lf 1302673)) (node (lf 59926672416805) (lf 15301640244) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 972865489837752332) (lf 14698569923) (lf 14698569923)) (lf 3260721)) (node (node (lf 117108525670547) (lf 774704901304713244) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 15435874368) (lf 135802505339063) (lf 135802505339063)) (node (lf 6778806307) (lf 828750302701420570) (lf 6778806307) (lf 6778806307)) (lf 3457387)) (node (node (lf 102814874558611) (lf 426024) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 126458467762266) (lf 15235375299) (lf 15235375299)) (node (lf 7315497005) (lf 118760543928362) (lf 7315497005) (lf 7315497005)) (lf 981870486713761803))) (node (node (node (lf 1630343) (lf 1053944574500093963) (lf 1630343) (lf 1630343)) (node (lf 29140078370853) (lf 94566053756972) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027432139) (lf 7453277314084833198088) (lf 14027432139) (lf 14027432139)) (lf 3260685)) (node (node (lf 3288473613) (lf 702645109048705048) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 7822338321638029361206) (lf 4228259887) (lf 4228259887)) (node (lf 12618104419007622332438) (lf 8781541968785162420236) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3350935)) (node (node (lf 87421443301523) (lf 8633895967397272535068) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 126457259802696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 891800691847544864) (lf 1892455) (lf 1892455)) (lf 3424633)) (node (node (lf 10478164982626875818004) (lf 981894675969933352) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 666609718919331852) (lf 1630279) (lf 1630279)) (node (lf 1076488969238724782) (lf 1071961177267748926) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112159514787880))) (node (node (node (lf 900803498022609030) (lf 1035937874518523976) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88859811120685952352403462) (lf 1026920777309929524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 972891877848776712) (lf 14027448523) (lf 14027448523)) (lf 3293463)) (node (node (lf 14027071633) (lf 8486340027006813945880) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 900822184887844922) (lf 35737416605737) (lf 35737416605737)) (node (lf 122060489244874) (lf 7305631310497920057364) (lf 122060489244874) (lf 122060489244874)) (lf 3342667)) (node (node (lf 119307280507029) (lf 112160655638556) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 1071983720075411622) (lf 828759099465662500) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060401163)) (node (node (lf 4228128799) (lf 14227767336) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177416278150) (lf 6493884492663606050824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023635) (lf 999917877820375110) (lf 2023635) (lf 2023635)) (lf 837764092583575563)))) (node (node (node (node (lf 548875) (lf 119852807651339) (lf 548875) (lf 548875)) (node (lf 35736342732825) (lf 981879282806980652) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829040083011) (lf 828744803935240200) (lf 58829040083011) (lf 58829040083011)) (lf 1007707)) (node (node (lf 918820095555379338) (lf 14228217940) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 58827831877675) (lf 981901273039798324) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724066449) (lf 828747003226963980) (lf 114912724066449) (lf 114912724066449)) (lf 3326247)) (node (node (lf 46731190509587) (lf 85765396955164) (lf 46731190509587) (lf 46731190509587)) (node (lf 1387172460461703204) (lf 112158239719488) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967062686) (lf 7305658333195195957270) (lf 14967062686) (lf 14967062686)) (lf 3375457)) (node (node (lf 7969822190145161576584) (lf 94561490010152) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047604256) (lf 14228062292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 109412288167125515646877738) (lf 972886382303821862) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85771235524636))) (node (node (node (lf 1409359877) (lf 954863182198259723) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 900814491527741484) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456714) (lf 828752500516749320) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3449251)) (node (node (lf 1433739) (lf 15301640203) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786292772) (lf 983092) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1531287651155091538) (lf 7010510422517748121612) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 3424565)) (node (node (lf 116558702747794) (lf 819740897712701468) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841255) (lf 918844283200045128) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789635) (lf 7674566195271317061658) (lf 15369789635) (lf 15369789635)) (lf 3244399)) (node (node (lf 120407194820755) (lf 954863182198259752) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295867587) (lf 8634112179761805312100) (lf 14295867587) (lf 14295867587)) (node (lf 1648378493627318350) (lf 891813893100847152) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 1035913685262712860))) (node (node (node (lf 40133852274697) (lf 109960223064128) (lf 40133852274697) (lf 40133852274697)) (node (lf 88255274378863047984037892) (lf 119858310889516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114362968260748) (lf 855785093397463048) (lf 114362968260748) (lf 114362968260748)) (lf 3211535)) (node (node (lf 5435957257) (lf 8486204919017992585240) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 8412670160794827784246) (lf 7449468971) (lf 7449468971)) (node (lf 14564262040) (lf 5903651739295679725588) (lf 14564262040) (lf 14564262040)) (lf 3506497)) (node (node (lf 6715326495144419672198) (lf 918820090991345692) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515672) (lf 8486457149184428113996) (lf 1515672) (lf 1515672)) (node (lf 6912794663) (lf 891813892027105312) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 88521223397525) (lf 109959216431144) (lf 88521223397525) (lf 88521223397525)) (node (lf 98530627489893313900199942) (lf 720657312494387220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1712305) (lf 118760813297738) (lf 1712305) (lf 1712305)) (lf 119856096297000))) (node (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 819750800901554310) (lf 116553870213172) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 5682263784414951669772) (lf 13893198023) (lf 13893198023)) (lf 3244315)) (node (node (lf 1543675923) (lf 10201071640) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 8043699252721969889338) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999919527894007962) (lf 8781370836397368541204) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178833)) (node (node (lf 101715094462601) (lf 8634031075386093895708) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356211759) (lf 13691191372) (lf 35738356211759) (lf 35738356211759)) (node (lf 8121016421) (lf 101166210170918) (lf 8121016421) (lf 8121016421)) (lf 83571943833624)) (node (node (lf 6375596059) (lf 14630469672) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453641) (lf 972854494452875272) (lf 44535120453641) (lf 44535120453641)) (lf 1728691) (lf 1026915279751708683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 11543150636) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 828747002958528520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 893021)) (node (node (lf 385041) (lf 1026940568519524363) (lf 385041) (lf 385041)) (node (lf 90068884532267569981440010) (lf 119852807929908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 7674539165976971395084) (lf 1728595) (lf 1728595)) (lf 3260715)) (node (node (lf 46732801155093) (lf 900805692213231644) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1053958868151468096) (lf 1499191) (lf 1499191)) (node (lf 6376005665) (lf 118759605059606) (lf 6376005665) (lf 6376005665)) (lf 3514795)) (node (node (lf 50031738740763) (lf 1026915279751708712) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630403) (lf 125352379449430) (lf 1630403) (lf 1630403)) (node (lf 15973834954) (lf 8781587019075087368230) (lf 15973834954) (lf 15973834954)) (lf 900805696441352220))) (node (node (node (lf 1105927) (lf 12214919222) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162635) (lf 7305658325498614562824) (lf 59928820162635) (lf 59928820162635)) (lf 3211529)) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 11812577444) (lf 900819985864589366) (lf 11812577444) (lf 11812577444)) (node (lf 14295916693) (lf 855785093665898508) (lf 14295916693) (lf 14295916693)) (lf 3359031)) (node (node (lf 47830836387863) (lf 1026906483658752028) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505322663) (lf 116561655005256) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007331) (lf 118759605092378) (lf 15504007331) (lf 15504007331)) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 12214255656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369609417) (lf 128658162139236) (lf 15369609417) (lf 15369609417)) (node (lf 1648378493358686254) (lf 7674737344151785357360) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 10470088732))) (node (node (node (lf 79791760605864921497911300) (lf 9060679744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15302172834) (lf 126455380754476) (lf 15302172834) (lf 15302172834)) (node (lf 6376005711) (lf 118759604944904) (lf 6376005711) (lf 6376005711)) (lf 3326223)) (node (node (lf 9731940489) (lf 837753097467265048) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 12214517814) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961290) (lf 7453178241490100633620) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211591)) (node (node (lf 819742003734659206) (lf 7822320292945868685340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 112158239801420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 131407143526567) (lf 999900283084193824) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 720662262378037388) (lf 1035940071326973992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 101166210785318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 130856380727406) (lf 974931) (lf 974931)) (lf 126453166161960))) (node (node (node (lf 1663115) (lf 981896874993221643) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 918844280247222324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 666609713483513868) (lf 16040714439) (lf 16040714439)) (lf 3391773)) (node (node (lf 1812127763) (lf 954846689658306584) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 954865383637680186) (lf 97318457409680) (lf 97318457409680)) (node (lf 761941) (lf 891813891221798932) (lf 761941) (lf 761941)) (lf 3375445)) (node (node (lf 119307817394325) (lf 85769960734748) (lf 119307817394325) (lf 119307817394325)) (node (lf 11732412989545260630046) (lf 116556286312532) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8121016361) (lf 7674638259462424887334) (lf 8121016361) (lf 8121016361)) (lf 918817896196046872)) (node (node (lf 10805829787) (lf 15301640232) (lf 10805829787) (lf 10805829787)) (node (lf 14564270279) (lf 5903624711100845686792) (lf 14564270279) (lf 14564270279)) (lf 958549) (lf 102263909990452)))) (node (node (node (node (lf 1204363) (lf 9060679732) (lf 1204363) (lf 1204363)) (node (lf 88521357631641) (lf 819749698234925100) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410282221763) (lf 6493974564656153624584) (lf 120410282221763) (lf 120410282221763)) (lf 3195139)) (node (node (lf 647215) (lf 119855828107354) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 119854821228596) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 7010483400919983849484) (lf 5839151123) (lf 5839151123)) (lf 3457325)) (node (node (lf 83417800140907063963435012) (lf 1035913683047612444) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957927) (lf 704576) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520355377184) (lf 972886381230080022) (lf 193520355377184) (lf 193520355377184)) (lf 3178857)) (node (node (lf 85232590957989897410068490) (lf 100059182432296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 15704342614) (lf 13624729795) (lf 13624729795)) (node (lf 7315742797) (lf 108863999754282) (lf 7315742797) (lf 7315742797)) (lf 954848891969896476))) (node (node (node (lf 581639) (lf 954865381221548043) (lf 581639) (lf 581639)) (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162573) (lf 101164196904968) (lf 59928820162573) (lf 59928820162573)) (lf 3326217)) (node (node (lf 7600842271574581133446) (lf 1106040) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634421388) (lf 12214337590) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641372183) (lf 7674701295563557027852) (lf 52232641372183) (lf 52232641372183)) (lf 3522875)) (node (node (lf 84022336846697872777953286) (lf 7527091322972686172188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 1026930674257133640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315693605) (lf 6494001599448057430048) (lf 7315693605) (lf 7315693605)) (lf 3506547)) (node (node (lf 18143888236565) (lf 126450682822696) (lf 18143888236565) (lf 18143888236565)) (node (lf 125358017413314) (lf 15436021862) (lf 125358017413314) (lf 125358017413314)) (node (lf 16040943791) (lf 909831590682116158) (lf 16040943791) (lf 16040943791)) (lf 102263909990440))) (node (node (node (lf 83572548509830) (lf 954873081225707592) (lf 83572548509830) (lf 83572548509830)) (node (lf 88858040197222780681601030) (lf 900819985864507444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 972886380290555912) (lf 7449731147) (lf 7449731147)) (lf 3162391)) (node (node (lf 10805715081) (lf 1035911484024455192) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 125356540198966) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066955) (lf 6051252713483388846100) (lf 122610245066955) (lf 122610245066955)) (lf 3342663)) (node (node (lf 18143619768329) (lf 7822338307344378200092) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454618) (lf 119860458373196) (lf 104466155454618) (lf 104466155454618)) (node (lf 131407143297191) (lf 972891879459389472) (lf 131407143297191) (lf 131407143297191)) (lf 3539325)) (node (node (lf 87971467526284) (lf 1026937269984591912) (lf 87971467526284) (lf 87971467526284)) (node (lf 127007486173379) (lf 5534653800828964536328) (lf 127007486173379) (lf 127007486173379)) (node (lf 811059) (lf 972888583474593862) (lf 811059) (lf 811059)) (lf 327691))) (node (node (node (lf 81000833945388945089052676) (lf 13691347020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663433) (lf 954875276826345524) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465229) (lf 7305577262904345001996) (lf 5436465229) (lf 5436465229)) (lf 3178785)) (node (node (lf 14161191059) (lf 116558433779736) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 125356808634426) (lf 3959873587) (lf 3959873587)) (node (lf 6241820701) (lf 8191246162823429537812) (lf 6241820701) (lf 6241820701)) (lf 3539285)) (node (node (lf 101715631349897) (lf 119857237147676) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015844192430) (lf 119860995244116) (lf 105015844192430) (lf 105015844192430)) (node (lf 6778593321) (lf 909828290939273254) (lf 6778593321) (lf 6778593321)) (lf 981868290979348504)) (node (node (lf 10671579287) (lf 128650914381864) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125705) (lf 7305577260705321746440) (lf 119310502125705) (lf 119310502125705)) (lf 8121147479) (lf 112159246352436))))) (node (node (node (node (node (lf 548869) (lf 116557561364532) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 900814488306352172) (lf 14966841503) (lf 14966841503)) (node (lf 972891882211819656) (lf 5903633718300100444168) (lf 972891882211819656) (lf 972891882211819656)) (lf 16577773750)) (node (node (lf 112711552868493) (lf 1053958870366240852) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751766537) (lf 112158239719476) (lf 2751766537) (lf 2751766537)) (node (lf 14027448525) (lf 8781316788803793485836) (lf 14027448525) (lf 14027448525)) (lf 3227943)) (node (node (lf 14161240211) (lf 128653061865496) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 13422362688) (lf 12550824099) (lf 12550824099)) (node (lf 52232909938767) (lf 972865490508840982) (lf 52232909938767) (lf 52232909938767)) (lf 3440987)) (node (node (lf 7969714099905612644488) (lf 1053928082765594652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356162593) (lf 126458065109076) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930564976683) (lf 8191210143922015158310) (lf 59930564976683) (lf 59930564976683)) (lf 85771235426332))) (node (node (node (lf 1597603) (lf 100064618348598) (lf 1597603) (lf 1597603)) (node (lf 88521290514576) (lf 94566053576748) (lf 88521290514576) (lf 88521290514576)) (node (lf 129207314768067) (lf 972865489569316872) (lf 129207314768067) (lf 129207314768067)) (lf 3318163)) (node (node (lf 1433745) (lf 1053967666459263076) (lf 1433745) (lf 1433745)) (node (lf 59926672416781) (lf 15435874356) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 972867688861040652) (lf 14698569875) (lf 14698569875)) (lf 3309873)) (node (node (lf 117108525703317) (lf 8412490002516081475612) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 15704342592) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 7010483408616565243930) (lf 7181492323) (lf 7181492323)) (lf 3342701)) (node (node (lf 120407060603027) (lf 837769590141796392) (lf 120407060603027) (lf 120407060603027)) (node (lf 13758963907) (lf 1053962167626055770) (lf 13758963907) (lf 13758963907)) (node (lf 13429720636300764741676) (lf 118760812396586) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 981870490002604060))) (node (node (node (lf 1122313) (lf 1053944576715079738) (lf 1122313) (lf 1122313)) (node (lf 55528357437477) (lf 11543429164) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 7674638242969750470664) (lf 114912724082829) (lf 114912724082829)) (lf 3293453)) (node (node (lf 5435957261) (lf 7379400274593406222360) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 8043699250522946633782) (lf 7449485359) (lf 7449485359)) (node (lf 119311307448473) (lf 999917873928060940) (lf 119311307448473) (lf 119311307448473)) (lf 3375425)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416630936) (lf 128656283091016) (lf 12416630936) (lf 12416630936)) (node (lf 6913024071) (lf 828759099197227040) (lf 6913024071) (lf 6913024071)) (lf 3449251)) (node (node (lf 10478164982626875817996) (lf 1026930672914726952) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47833655337027) (lf 720652914447876108) (lf 47833655337027) (lf 47833655337027)) (node (lf 1958097) (lf 936857586492899398) (lf 1958097) (lf 1958097)) (lf 116553870016523))) (node (node (node (lf 1138699) (lf 1053952273028038728) (lf 1138699) (lf 1138699)) (node (lf 127005338427555) (lf 12214255668) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027448519) (lf 8191291192222633558024) (lf 14027448519) (lf 14027448519)) (lf 3326231)) (node (node (lf 14027202705) (lf 102264782405656) (lf 14027202705) (lf 14027202705)) (node (lf 26941055115281) (lf 12482773050) (lf 26941055115281) (lf 26941055115281)) (node (lf 122060489244826) (lf 7453205263087864905748) (lf 122060489244826) (lf 122060489244826)) (lf 3391821)) (node (node (lf 88520954929289) (lf 8043735265026314502172) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244535) (lf 126457528238156) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108012517094375590) (lf 855785095276511268) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 702645113813434392)) (node (node (lf 6375612447) (lf 125351037157416) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 828739306377019400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 8781650087062056714310) (lf 2023603) (lf 2023603)) (lf 918828887084204043)))) (node (node (node (node (lf 286739) (lf 119856096297012) (lf 286739) (lf 286739)) (node (lf 2214830105) (lf 1026915279751774252) (lf 2214830105) (lf 2214830105)) (node (lf 58829979623499) (lf 7674521149379438624776) (lf 58829979623499) (lf 58829979623499)) (lf 1007675)) (node (node (lf 918828891648401546) (lf 119856096297046) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 58827831894059) (lf 1035944469373550644) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027432081) (lf 7010456379322219577356) (lf 14027432081) (lf 14027432081)) (lf 3162411)) (node (node (lf 46732801122323) (lf 819740897712603164) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461703188) (lf 13690830912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610177917086) (lf 855785094336987158) (lf 122610177917086) (lf 122610177917086)) (lf 3408225)) (node (node (lf 7969822190145161560200) (lf 819749693805658152) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 175926222913568) (lf 119854821228630) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411962059) (lf 8191246172719034187814) (lf 131407411962059) (lf 131407411962059)) (lf 819740903148535836))) (node (node (node (lf 2483101701) (lf 100061329932299) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 8634058123378647646346) (lf 7674584199774221926408) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3514795)) (node (node (lf 1695883) (lf 15301959780) (lf 1695883) (lf 1695883)) (node (lf 11068532857727317475340) (lf 837769590544482358) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544308438262509879316) (lf 7305658327697637818380) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3473717)) (node (node (lf 116558702772373) (lf 900805692213329948) (lf 116558702772373) (lf 116558702772373)) (node (lf 105015642841239) (lf 112163608428616) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 972865490777276442) (lf 15369789603) (lf 15369789603)) (lf 3285391)) (node (node (lf 120409073901723) (lf 1026920777309929512) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369609411) (lf 1035953266674679908) (lf 15369609411) (lf 15369609411)) (node (lf 1648378493627318318) (lf 936849889374634032) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 1035913685531148316))) (node (node (node (lf 40134926082057) (lf 116557292929088) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692565667) (lf 8634103141776224976940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (lf 3244303)) (node (node (lf 3288604689) (lf 702645112806801432) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 8634031089679745056822) (lf 4228243495) (lf 4228243495)) (node (lf 119311240331416) (lf 693635709294297108) (lf 119311240331416) (lf 119311240331416)) (lf 3522881)) (node (node (lf 711652314142883974) (lf 981870486714056732) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1531963) (lf 8634031101774372962380) (lf 1531963) (lf 1531963)) (node (lf 61029808365639) (lf 909828290536620064) (lf 61029808365639) (lf 61029808365639)) (lf 3219847)) (node (node (lf 88521223397517) (lf 13422362664) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 936830094608564244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15973613744) (lf 999910180299456586) (lf 15973613744) (lf 15973613744)) (lf 125353386082344))) (node (node (node (lf 614411) (lf 954875276826345483) (lf 614411) (lf 614411)) (node (lf 1035923583015338118) (lf 125351036977204) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972619) (lf 5903624713299868942348) (lf 14966972619) (lf 14966972619)) (lf 3277083)) (node (node (lf 1812111379) (lf 8043681219631762702360) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681310224) (lf 918836586618650682) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 761947) (lf 6494001592850987663380) (lf 761947) (lf 761947)) (lf 3211601)) (node (node (lf 119307280507017) (lf 954848890963263516) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576148527) (lf 1026937269984608340) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913040457) (lf 828759099599880230) (lf 6913040457) (lf 6913040457)) (lf 83572212269080)) (node (node (lf 4228112407) (lf 1035953265466703912) (lf 4228112407) (lf 4228112407)) (node (lf 4899528713) (lf 8190984947447971807240) (lf 4899528713) (lf 4899528713)) (lf 135255098540210) (lf 100064618266676)))) (node (node (node (node (lf 1204359) (lf 126453166161972) (lf 1204359) (lf 1204359)) (node (lf 4362346521) (lf 819749695953223724) (lf 4362346521) (lf 4362346521)) (node (lf 113813212455107) (lf 7674539163777948139528) (lf 113813212455107) (lf 113813212455107)) (lf 1711434936395595868)) (node (node (lf 647185) (lf 1026940571136852058) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 128649974693940) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 972862191302819852) (lf 5839167571) (lf 5839167571)) (lf 3309867)) (node (node (lf 29139004465157) (lf 918820090991149084) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 116556286296128) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520355475536) (lf 999900282413105174) (lf 193520355475536) (lf 193520355475536)) (lf 3424613)) (node (node (lf 50031738707987) (lf 1053936877918584872) (lf 50031738707987) (lf 50031738707987)) (node (lf 1663171) (lf 15301640278) (lf 1663171) (lf 1663171)) (node (lf 15772434634) (lf 8781650069469870669862) (lf 15772434634) (lf 15772434634)) (lf 900805696709787676))) (node (node (node (lf 73735) (lf 900822189384204346) (lf 73735) (lf 73735)) (node (lf 12013838499) (lf 8633995055385167888428) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 7674593206973476683784) (lf 44535388921869) (lf 44535388921869)) (lf 3227913)) (node (node (lf 1433759) (lf 15436177510) (lf 1433759) (lf 1433759)) (node (lf 96768634421388) (lf 954863182198341686) (lf 96768634421388) (lf 96768634421388)) (node (lf 14564368533) (lf 891813890684928012) (lf 14564368533) (lf 14564368533)) (lf 3359035)) (node (node (lf 47832447000599) (lf 1035913683047710748) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 13422477384) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442819) (lf 7674737332057157451802) (lf 15772442819) (lf 15772442819)) (lf 3359091)) (node (node (lf 8043618172539944263818) (lf 102258876825640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15369674953) (lf 15301804132) (lf 15369674953) (lf 15369674953)) (node (lf 13503516619794991923246) (lf 972886382974910512) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3489988615))) (node (node (node (lf 79791760605869319544422404) (lf 1105984) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125355869642914) (lf 1053936878858616876) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449747535) (lf 999900281473581064) (lf 7449747535) (lf 7449747535)) (lf 3178773)) (node (node (lf 10805715085) (lf 83567179005976) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 8634058111277509328950) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357961242) (lf 7674539170375017906196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227975)) (node (node (lf 1253401) (lf 8486403079600620503068) (lf 1253401) (lf 1253401)) (node (lf 11585104749883086422042) (lf 13690912844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 127008828350631) (lf 7674737335355692335136) (lf 127008828350631) (lf 127008828350631)) (lf 3441021)) (node (node (lf 87971467575444) (lf 1053954470104891432) (lf 87971467575444) (lf 87971467575444)) (node (lf 113812943986883) (lf 101166210834470) (lf 113812943986883) (lf 113812943986883)) (node (lf 974899) (lf 1071978769453793374) (lf 974899) (lf 974899)) (lf 128652189450280))) (node (node (node (lf 1155085) (lf 981896878281670732) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 1026930672914726964) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 6493920523659648335884) (lf 16040845519) (lf 16040845519)) (lf 3440925)) (node (node (lf 10134659219) (lf 8043735262827291246616) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 116560715481146) (lf 1466419) (lf 1466419)) (node (lf 761933) (lf 118759605043220) (lf 761933) (lf 761933)) (lf 3391829)) (node (node (lf 101715094446217) (lf 10469687324) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911309487) (lf 14227783764) (lf 105015911309487) (lf 105015911309487)) (node (lf 6912811049) (lf 8191147093527231856678) (lf 6912811049) (lf 6912811049)) (lf 954846692946640920)) (node (node (lf 10805829783) (lf 1053968763756265512) (lf 10805829783) (lf 10805829783)) (node (lf 13490512009) (lf 6124985639985762959368) (lf 13490512009) (lf 13490512009)) (lf 958517) (lf 9060220980)))) (node (node (node (node (lf 1335435) (lf 1105972) (lf 1335435) (lf 1335435)) (node (lf 88521223381137) (lf 100067101294636) (lf 88521223381137) (lf 88521223381137)) (node (lf 129206375243971) (lf 828750301493461000) (lf 129206375243971) (lf 129206375243971)) (lf 3227907)) (node (node (lf 81605370723245044590002182) (lf 119856096542810) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964965) (lf 14630469684) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 7305631306099873546252) (lf 14698586323) (lf 14698586323)) (lf 3178801)) (node (node (lf 83418980732527781374738436) (lf 1053928081825529884) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957911) (lf 14630469696) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520221159456) (lf 972891878788300822) (lf 193520221159456) (lf 193520221159456)) (lf 3211625)) (node (node (lf 87421711769747) (lf 112155286732840) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161600707) (lf 983126) (lf 14161600707) (lf 14161600707)) (node (lf 7315742765) (lf 14497021994) (lf 7315742765) (lf 7315742765)) (lf 954848888546885643))) (node (node (node (lf 1122439) (lf 954865384912748602) (lf 1122439) (lf 1122439)) (node (lf 1017911383462019235) (lf 8634031084182186917932) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12249124504285802504266) (lf 936823494652805128) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 3178765)) (node (node (lf 1187857) (lf 983051) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 8043681236124437119030) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 7453376395475658784780) (lf 65426780905495) (lf 65426780905495)) (lf 3244351)) (node (node (lf 84023517438318590189256710) (lf 7822239228152575868956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 125357748158536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13134604257418382426148) (lf 828753601639006240) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3252619)) (node (node (lf 18143888236557) (lf 8053588008) (lf 18143888236557) (lf 18143888236557)) (node (lf 125358554284226) (lf 15704457322) (lf 125358554284226) (lf 125358554284226)) (node (lf 16040911055) (lf 936853188446388286) (lf 16040911055) (lf 16040911055)) (lf 109960223064104))) (node (node (node (lf 900803498022609030) (lf 109960223178824) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88859811084653856798556166) (lf 954863182198259764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 8191246156226359771144) (lf 6375989319) (lf 6375989319)) (lf 3211543)) (node (node (lf 11879456905) (lf 83570937200664) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 126456051843126) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 720657307058569236) (lf 122610245066907) (lf 122610245066907)) (lf 3162443)) (node (node (lf 18143619751945) (lf 8043699236229295472668) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752216218) (lf 8486529206778466173004) (lf 12752216218) (lf 12752216218)) (node (lf 135805189808295) (lf 999917875270238240) (lf 135805189808295) (lf 135805189808295)) (lf 3383707)) (node (node (lf 1302559) (lf 1035944469373550632) (lf 1302559) (lf 1302559)) (node (lf 927851487757353094) (lf 5682227753418909384712) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 679987) (lf 8781560015069509140550) (lf 679987) (lf 679987)) (lf 1138728))) (node (node (node (lf 81000834017446539126980612) (lf 981901276328181844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670247) (lf 112155958018100) (lf 3288670247) (lf 3288670247)) (node (lf 5436448841) (lf 7453151215494289850380) (lf 5436448841) (lf 5436448841)) (lf 3244321)) (node (node (lf 10403111059) (lf 10201251864) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 126456320278586) (lf 3691405347) (lf 3691405347)) (node (lf 6241755165) (lf 972891878654083092) (lf 6241755165) (lf 6241755165)) (lf 3359063)) (node (node (lf 119307817394313) (lf 8634103132980131954716) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015844192414) (lf 8634103163766457532500) (lf 105015844192414) (lf 105015844192414)) (node (lf 8120770601) (lf 936849888703545382) (lf 8120770601) (lf 8120770601)) (lf 1026904287253135384)) (node (node (lf 12819095707) (lf 15704342568) (lf 12819095707) (lf 12819095707)) (node (lf 14564335817) (lf 7453151213295266594824) (lf 14564335817) (lf 14564335817)) (lf 8121147447) (lf 112155286732811))))))
set_option maxRecDepth 524288 in
private def p30951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2a795c0ed02b204f2794c07304023bca793c1f701793c9601383c09e4708d412a4f21828e0422348c23504a51946348829480c300fc030409f8ca2027a76fc03b1dbd3c7e073846701793c7624d8e0a9de7039c330c4690179193e01b809f006e193c39f86611de604f278dc29705d93c660368eac9cc31b4c319464b813e39843254627806e01bc3138efc9e2f19ac36a4ef587263bd2747ce8f013d39d61648e749e2b1b54370c74f0dc110b603a842c9e2700dc04f864b0e9a18cc02a80051dd93c4617980bc9d2b027c74a813e8daf027c325864f0e9a1cfc31986d700a6001c1e64f0f86660e12218c07508613c3602182d501793c260f5806b1e113c2e18b8e7e9e1303d4783c3171d593c16015807e8ca7027c3298f038e161cc42da4f018c6e1a4a778c0cb08b23bc277ec451006e0e4c77e4eff806e3bf61f683ce9df7032c22f854d1de13be604f864f0c6e015232ac655013d3bde01b815d027d3bd62c484149de70c5413646f18c6e1bc2778c28907de188601b86209ddf192c04f4a2186a22882776ce7704bd1cbe397809e8e731d5439c85e09dd700dc13c802f00a13ba631b86a29dcf112c2494ee582ba032413e82c31cfd3b8e1c382ee9cff00dc74d870b0d16097400780051cfd3a6e01b863b0cca3a6a747ce8f04c51cbe32886c18e5e1b02770c29705e93b7e07a81e900da0d4418b81991da23a5c33646978e161a5a0a8c04102a13b760208205029d1b7636286dc9db71c2c338464d8c9a027a76ccec3071d3b5e06c82f49d633ac410d4e89846a3a2276ac17306993b4e31b86429da303d409e429186a20a42767c4ef0936140c26b4e5980863962766c2d707013b2e03682909d930b941c746b98eaa1ae2763c6f30d8a19221efc04508ce0e541ef46478d2e1c2c3234ec581b20acc17a408b80e20364159808a9d871d1436546258e161892760c2d504d939b630b87430eaa1d4a02ec0a501620172317c62f0df5396616a8e6c8e231c4428c47058eaa1c1235bce590d6d1d163a387449d7f194c04f46f78eaa1bda75ec5f705f60c3a318c3890c621ada75dc2fb061918ae31586169d7311ac05e4eb781aa18a275ac23504a139462fb82fb1ca13a061498691813e3a04348468f8e9a1a3a759c2330aa20992343c73f0d0d3ac633f86378e7e18da750c03b04fa3a82757c15d04353ab601c809f1d2a050a728c30d1ca20d52755c75f0d6d3aa607282288d431a4435082ec9d4300b402846418e9e1902739ce7305d938162f086171c0a1cda749c74f0d213a3e74986868d0700ec750462980e2022a313c6dd013e18a432a461b8d061a2c30d86270c661b6c7474ea78c9e027a310c09f0c96193c30d86210c661b5c747ce8f00a93a9639f86d69d471a2c38586da9d4308cc12f4e9f872612f41ea4e9d81ea3a4274dc051000604f2350c74f0d413a6603a846501793a46748809e9d2f1cfc3304e958cc23a4e39f864e9d231944717813c8d4f189c3534e8f800e0f3a32ec74d0cb93a360ab805c9d1700e401780c902ba39c6028809f1ce218ca744c2db00860c84136466f8e5e19ba73dce7b0d053a1e0f4813c9d0b1d343414e83807e0172335c74f0cd51b4e3a686d29d031d3c32641b780e606da331c6630e5e1a2273fc13d00a239f632e8e7b8e9a18ca32cc74f0cb1388e03a8e229cf3189c3454e778d16027c31386529ceb08cc12e4e73813e1a7c738c74d0c9539be02182db1cdb08d41364063807e018a735c045072a0f8a3a8c02704a10dfe3a88616837301cc0dc437d86fe02dc1be4e6981720e02728ce510d6d399e11d823d0bdd18be31787489ccb042c0c34e4d9c9a1ada355c7550d55398e17083889cc3186c37684829cbf03941134e57840e0e0405d85108a37185c28d8e570ea53976389862f1cb71b341c546c79c4e00a2318c6310d8d396631886c707151ad63af86b49caf1d543874e5584260e2a356c21f0d59394e10586ad824e075a316c6ad071618b43654e518ebe1aa2727c30f1c53185c71486ac8c1317c4304473b8e76178237cc7470df11bd637a87038ebe1c0a726c75f0e81392e07182f48dff1d7c37f4e498e8e1ab2723c603026e130a722c5170e231d143a387109c8717d424b84ac9c8308dc1b04e3f807e037c02e4e3d80ea11b41ce84309c7731941f58c5c9c730bb4341874d0d3d38de05280a90a1538d605480b9044538ce02283de9c631b64717c72f0cc538b605780b5005138ae30b87171c531d1c3ab4e27846e08e42f74e25808a11b41ef4e2388de10c2710c4770179387e07e84a89c3b07ec2854e1b804a04b270cc0dd007e05f402e405f81ba00fc0bf840300bd08ae05180b1044d089611580a50449385e05b82269c2b00fc06f8060844307ec1104e0d80ea0e5c706450d88ce01141f9839507c1142628680b90a11384e01f80e108020182708c1fb08d2143a707c03f01c2100402f4e0d888a11942144df18c2e0e243a987550d9118ae3ab862d0d5a1d4c31587431be1382e279860d081e1674704c4d51c0f185c3818e058ebe1d42701c60d09e61694700c2ad1bff185c34e87350eb137f630684f3081e136a6fdc107036937e62f485e50ace158416e826c9bef17c42ff86089beb128425180289be717c46f8c6090bae0c326f7c60f05fa0d9c1a94ded89de1834281849b09a9) (ReplayFast.packedGroup 6 0x127c25c4ffd89f611027fdc7370e4616327fcc39907753fde0d48ff5884213aa7f9cfe5095d3fc629585909fdf10842724fed8cf21d4a7f5c70f0a2d3fa60d484e69fcf14bc0144fe58df63f8e3a486089fc31d1425785d50c113f7e10b851e9fbb14bc7edc52d00513f1e27c8fc69fb3127c2724f1185e23c427e0c4f11f813b0e761838a9faf049c25c4fd5823607227e9c36507153f460bd81d69f9f185c2e8860886af0dfc17d8eab06ad3f3617d83569f9739b43044fc99f8619da7e3c06b00d23f1610981c68e0f3b3c3838fc38e8a18227e0c49909b53efe01d86db1d4a39e4753800b04bd3ef6037845d0e293eee03880d701793ee61ca83f51c653ede1a883749f6b0a247d9c39307de3ec61e78faf9cc201527d6c1fb01ca19827d5c039097a1d3c71881429f5300c401c80c31f4e1d3432e863e9f4f070c03d4371858a0e1c1b84fa58a6216427d1c2c5070e3afc36183709f433984029416781fe059a7cfc1fd01fe06ca26fc4df1bf53e762a485b09f370b5c17a42578bde389c014852d04ad1896312825e9f33074c1124f97880a019279ac5391e693e56268850a9f2711a428843a18aa615642f7439f87420e7c2f7465180da0b2c1a886509f233a4c14a4e7b9cf6097a397c3170e5e198c12e4d139a2636f27c7ceef07751ca6394870709a93e3672082549f1708bc7758f899cf609727c3c041040602f27c2ced300f93e0e7bb83809f0305b471f4f2780823c9a7bfc43300f93df61668ea69ef70d4416586690d1e3de400782949ef30d440f581989eef0e0c7bac30106c13dce16b82071de538861038e209ee314c42cb4f6f8b7602f27b6ceef077d3dae19b832f0bdd3da623983e69c430b7c7104f678a56165a7b2c65b0c853d8e32c811e9ec30e542398e329def00ac0608ef69ebf0bec1a94f5d8806018a7adc4671c653d6618686ab0d920e227abc46709253d561ca8e329ea70e541dd4f518e2a195431986dd00aa3d3e00383cc9e9b38e412f4f4b897a050a7a4c39507cd3d1e00c82509e8b1a9c1774f438a8a0f9a7a0c47507c93cfe16f8f2b88ea02f211cc2510472165a78fc2df070138ae715853e9e131c042f04f0581ea0784321863f1d2e19a409e8199062a3bfe1a7837a9df7036c225808e9def01ec32382929deb185c778c6cf07153bbe1cd83990bdd3bb60288e7d1d0d3b9616f83828d430b0414c82310d420a4a771c0e509253ace07b814e86870574743433b8676179c1a14ea39d460f3a327c0430c9d141e0f985069d3f118c2da4e8f80763bb2745c03b1d1d39460378ef08ebf0b0c77d462788b2189a30dc03d0c351d760f18e8a852301b4148475b858a3b8a3acc06f1de91d5e1678f088eab00f4759474f88b63a7a3a6c1e31e551d1e0228f1e8e7f078c77b473d83c63b9239dc4531dfd1cd60348f048e67183c7284055806e0152028c03700a1015e01b805680a700dc0294059806e01622c6c60b0b19162e305858a89b3183426c44d58c1a135229fc5f30a7d0666035819884bb00ec12e407f80d201fa149c06d0525066e035819a833b01ac0ce43d1807a0f421e7c03d079d01ee034807a882701bc20943cd807a0f321eac03d07a90f4e01e83d284c300ec13042658076099212fc03b04bd098e01d8262828700e40a1413f807204fa0a0c039028104f601c813c882301bc208407d80d201f2040c06901010c462fb8310861f17dc18743138bee0c4a258c5f5096112be2fa84ae861b17dc186429580da0a5220ac06f08290d4e307835289b7183426d44d78c1a135a1abc60f06ad0d563078354895b17d425647298e8e1cea38bc7470e2d1c963aa873c8dcf1d54373469b8eaa1a6a33ac7550ce9187e39f861e8e431cfc390465b8e7e196a38ac74d1ddd18663a686188dbf1d3439446d18e9a1b7a367c6d10d9d1af636886bc8d671b44359467b8da219ea389c7150e251c2638a87088e031c5438046fb8e2a1bea375c7150dd519e638a86788e471cd439246e98e6a1ba238cc7350e31188e3af86228d8b1d7c39145a78d8a169a398c6c50e651bce36286f28e171c2c39846818e161a0230ec74f0c39185e3ae86168ea71d6c30b473d8ea6185a39bc7590c2d1c9e3ab86168bc31cf42f046238e6e17822d3c7270b4d005631180148c3f187c00a461d8c3a005230cc61900293ce606480371e713cf61a881eb05960dc273ac03b1ce93a1e07a80391d0d3cde0f08f369e7703547414ec180863b0275dc5f71d753b3e3068ece885301d4214409180e20242047c071011d09b6021826c885701d4215442f80ea10ba13ac04304e909c6021827084df010c1374273808609ca1f0c04507c10536020814c82ab01040aa4065807e0192046c0710119053e020814e9bf701cc6fd41b580e606d20d9c07303650f8e02283e287cb01141f24e25873a389279cceb100a13cde03580ef037a066279ac53700511a7635787350d393cce13e8ee29d43032c7504ce783ee054e020815282cf01040fb81670299328665081bf037a31fa650cca10382339a798c2c5019e0e1c1754f2f84ee0bb2768c0d51d1b00fc746472f83d600ec18b8ed08a0f141c0a186650d860dd2283c5070e5e0dd21f3c04507cd3cb60fd85109db73a6c361c70b0d851a2e76d868a9a2735f418b8d128dcb1b1437246698e9a19a2312c0150c4a)) (q (ReplayFast.packedGroup 6 0x10401f8035189231746088c3908be07c42a6827f088a112c6318bed0e9e0314861511b808a446c67d83ed19fd446e01f8c02a21f01148878dc907da374288cc045007e173488a8c051c7544561f79114a22f00fc613851518c94456022803f1c75444e1198e8e8d070b243414f8b84f23e2a888c3150705443e01f8c54a21b15cc3e9510b835242f283ad0751d79379e25b8de6a21312dc0bd812a9bcf05ec6f351078a2231a2881c0b1014643d2602c3f11bc115a601f85692206436c60251058db23a947178ea7001204fa451c54d114622c2881d103069a440c2b4803f02f6436c634510387d200fc2b490f718a943ee2948542914715cc2bc88a2a1d31b843424f0b859e3c2a6aec0411a3e02c4051815702ba08a46ae45698ad243ec1f483ef21d202d405880450a2237922b4c3ef0ad133f635583128ad302d4058804519f915962b485e30ac9440605880a321d543ee02290fb21ff0fbc67a50fd82ea365a87dc04521f60fbc6e450fb87d243da87cc04500860a046bd50f7896e13227b2c3f1189d36b608f84ab099136766ce829b1b5933f62888cfc9a53070c7b24c91992234a40e08c9e9923070c0de8c90a1eb05cc11450f3808a0104682815b19c943c6210859098bf00fc02290db18bd43be270850ea1db0fa426450dda1b64372875c181045143a60bd84cca0b707a482d50e78e861aac1864c1384923aea5efcbdf17ea2f6c0df8bf297bf2f7c5f081c118252f7e0e181bd17bd340e05880a302ae08a46814f6580fa3d9408f50e58eca3a52871c045007e0fac6274bfd808a00fc1f58bfca1c313d428c4fb1802600147d850df808a00fc1f58c209a07010401f8d02a1bb011401f83eb07e2317a7acc2f91eb141be837830ca1b702d40588510a1b300fc6344d039992340c5fd8041007e435e0ac8c0c9a070104664803f183d3326681815d02be3322681cce102b6340a86ac2650cc6050a6f3c0170255365e05880a30451363e6f38d8f0a92365a6f3c54d0a96379a869c1a903ad43463b882171099433e022804307de0a046c54d3d983209fc60e478b85020a2469e476d8f161db2866cbf9050233ba6b1c043007e43346b18281185d4336021803f04f60a1c61b50cb84fa09e46b250c9808a010c863c5290acd431631c86d907da0f34003805286e307941b850c385863efa860c2c31d1d186e30d825ea17f041407d81d6a17b0c041ae50bb845e42e6168825ea16f035403250b588ea0f82859c5c30a621582787c2db1e1d42c605480a70b8942be22490ad872e10a2855c0e3044d42a616380c51d4d429e733826ca14b134c0ce50a383e60b4c1ba50a183d203d40a1509f807207c475f509d874a17ba0b0c161029d426e1648264a1330ef41e084b7080d425e0e8900ea12b07bc0a148a581aa0182173c03d0aa201bc2c4823305ce097c452868c85cf0b9c34cc2930d32229639885b085cf0b9c3cec8a50b61163e238858f074a10aa3bbc7370e46162a3b6c7670eee046c3b6478ba12a1e2c08a879ca12b044c0888802887f169421f4fb38baa175c7d9471b8dd61c6a849c52b0b2542462d28079211f1cdc3748442a11b106c226508b81120ae2844c3ab0051421e2d1824705ca0ac2842c5f71931420e6b68d7d0b123612840c7271c920c3273dce7b00a941fe2f884f91f9541f603a807309d141ee81985188bc3178437d84aca0f313ec7e55077861e41d6359874b0c1141ce038801f04aa0aea838c071057141be38c86aea0d30be418748a58e163afa3eac8a50fa215b43ea48a58aea15ec452500ba016185a66fc245193338a475d4c8b991632640df81c119bd3266645807118ea06f464c4fe189ea17c43a987270df63f82667c40f09a91de603a8073199d1da63b490690ede046c3bc50698226044440347698ed21e3408a87a09f6712bc693c30f1a471acc37e4ce380e201cc0ec4ccf893e13aa645c07100e6322c69181c3199d327622c8fb286a7183c1a94c8f991e41a467181c11939323e6478d26a0db1bec3a48df6a0d70bec7274ed38056014c7698734992b070c0de8c9499a3400c2564c8f99a2070c6475069837a06fc63d4ca583823292833ce7d02793aae16a9060855317dc355872505520c4a1a9c59f051a0dfc7558352a0cb37b428187050e1e1462831c06d05823afa830c23504dd3c5622c839307aa3c5420a505f88ba0e4c2a883d4a0bb15441e9505b81ea3a5282cc06f08b61c5282bc2cf03e63a9a82ac0c5019e2f82829c0e320a307e405e504f81c641360fd80bca0970e2c824c6c90d961aac3a28df2a08f148c29f5045817a410e03983609cdb39b46fb4fa19f420f32820c0e501ae32027d7c45307da3ebc1e9503f8b121a8281ec02b086e01f281dc7310d3140e6119807b0c8e3b2a81bc1e901ea0662378c6f1090540d6769807aa0671c4c3a94f7f818200ac72f849303763dfa818c5931c7940be7068c7ea05b0b6c136502b81da03d46365029820a06e2813c61d0c693a5601c8e949e033c0476550258536408e1198ecaa04308c414e8ecaa03f14cc80ec6050bdd406e04382b8a03311842a483cea02f07f407f8154a01b11b4806501581b2023a809c08903b9404624b84aea01f03e40d9500d873a0f82805c67b039140262249007872e0eea802c2f90d660c32801c6fb0ea5400627785189fff) (ReplayFast.packedGroup 6 0x187c219849298a300fc6138bfd18c921463809115007e02c40518c0d044e0fa405a849318022fb40dd843308f6082c8838569006203b438084bd0f9e214432f86410cb201f408f80c509ea0e3c28f87130d99303601f856902b230346134c3d8bca17b41a24be797ce15a40858d02981b055c6cb4be7807e30545f390e318a52f9e2b4803f0082305460680ed0e020fa46108be70062316c2228c51072630f432f8c5f03e2436c62b4c3d808600fc618803517e630f262fcc15007e15a40208c0d0e0203b405a80b1027e12f42888c568c3f00c403480ed03c6224c06186430c7e3a5c30f871504b604f262dc3e9186b02d40518492984302d40518ee6982b0fbc3804bff9bae373c2c48da08f9f07c43b3c4bd027d1c063e78569008201143b38d1102b6010c6bd8701005a0fa405a80a307e20a046e384930866112c65b80c100a218d4320807d037608aa3b3c7010f9e01145ff8c211b6e308438085690f9e30d402283e9016a028c3b38c14986b30d41f48045180a330c0ad80b50162028c02280431b1a3a8431a86411efd313e00d84451c1a3ffc1dd4c35808a010468e4c21a2021c0260ac49318092ffe02291010b9a30123b3c44b18091c063e78569008a1c043b38d49182a2ffc02283e9016a028c1f884931aad2ffe0228bfe982b01140208d0501da010c6a0810b21e600b41f4801b193e030461a8c150c8601ec03e829708663d1c69d8c211dd530560228c9f0182010c6a0810b21e600b460a4c35808a327c08590f3005a02cc05880a3002e06ec64881b3069e35147708043008a350411982c901823b2c3498c158c6e0a0402847678ad2011438080431a82042c3e790f30162005c75082c30c661a3c3b381bb182a327c64881b31a8a0d3c8124c158ad21f3c38080450ece06ec08590f300863504750863b0d4e0b0c13e80cb01463c6c3144bff87e2112c6ab4767808a010468280ed021643cc0218d411d4218d432c8641019600b41f4811f09560fc46ab804500360eec219844b00fa327a380cbff0e021d9c3e7856902be0fa4022804300822ff46c58d1b1b6a3a8460a8de08ecf2ff43b3870117fe1f3c2b4810b0082011468d80ed02be032401683e90166028c00d82f52026433c0288c21877618d42558f628ecf1c045ff87cf0ad2057c08583e9008a010401f8767030e30845fe8d370082011468d815f005a305402080451a36010c6c580c9016602c40518eeb1ad60bd415982971982368c03d8edf1e0a3762610c7cf0ad20fa45fe8017016206cc1a780450086362c61082c91b45308602080451a36010c6c5815f019200b400c8c151dd635ac12882970566330481c8da2982b03b40af802d0c6a19646d6470197fe1f3c2b4815f019202c405180450086005c0dd81c3037a30546c58cc11a6e18a40d98297069e1c040458d6b1b463bac11782c91e011c0600b80b103660d3c02280431b1636d43808ea10c661a3c8118da2982b0fc43e74701808a0b0c1648d98898317f426087011fc52ffe5ff81e30f9e15a40208045008634340af80c9005a0fa405a80a3092610cc1408051089618d4644864111252ffe3e7856907d202d4051849317fe3004219815f019200b402280350b9a171c14080510c6618d432088931966331416184451f7a32fa600c0b501460fa47734bff816a028c1f484930f9e01142b4804317fe112c6574bff808201140218d0d01da02d405184930866057c064802d1a5212ac2648d8c97fb145486e48938386224a5f9c06d04661872458c0311127030c03e47d9818634a23e7c3e9112602d40518493007e011462e84c911621f642bc83b90f9d22c6022803f008630d42bf857704fe22c46218bf18b961592449c03f008a316c627889318ba0604610851518bd224e01f804507d2133462e4765862e1cf22b4c765112615a41f7803f07d2006c1dd84b7016a028c5fe8493180115a660a8765002e442467c8569112630543b283ef007e10cc22f80b10086010401a801718022fc45fb844508962ffc1c9854d0e9e1b54370841109a2134c5f981b52202077267cc765182a224c01f83ed0ad202c4051851521d62fd2449cc150eca15a405880a3008a224c6a68cf90a2a43ac6724d5d84ba35660ab83150695353660a8de70ec9224e3b283e90ad2140405a80a30926111426484b309ca0ee467a88930af2227267ac503112130560228043007e33d460a8c4f21f2171c3ec85652219347e3598312982b33d41f48d1f007e15a41f78bfb007e006c1dd844518a2112c2198393007e010460681f1008630c422f80b1006a005c2a6874f0daa1b8420884d109a630540da85cd039a310482a827f2185347e01f8765008a12dc87f8bfa99eb00fc67a8d1f07de314a68fc56919ea00fc3b283ed17f643f428a8c1e99eb1d942b4804519ea371c87e85151a9933ee2fe8608989318bc25647658ad24464624910f22361d9405880a321ea445a3b2d10f0eca01146f091030a2a35623b2c04300820fb46c98d1f1b7235743b24c49a23215a467d8c488ecb117c01a81f1097a1d9488ec0cb04fa0b0c38a8e950c66000c0284cfb87de0fa405a80a3092610cc0228043008200d400b8cfb1b6e34746c680cb03e209f41618445089637746619059005618fc319807d00a206ec0ab8128989344642b483e9016a028c24980450086))) (q (q (ReplayFast.packedGroup 6 0x183c2fb906a9b6f07f407f81b49b5f18243a186ab0dee2f3a37acded0dea31926abcfc91ac5351e1b28e5499fb06446b14b79a00612ba5b9cdaf1a8e14546d94b6f823604544684b1599fa1d0a474c96911d22de2545c4991f821bd4256496d94e62a7c49d896d153123de5d48499162923d61cb843091d3084c8328b6e919306145f588c911ea25b447b48c5830a13345f588e91aae2312386c7030e1924c64988a8b12db084c8324809892e25b23f7c81d10121fbc8368c64962b262408d8b9d177e25b62fe8ff28d9725b458a8b8916e639542fe8fc30d9536d61098dad9d8637da6d1ce49061d36862f885f5152136663058ffa8ff702543fd4d978312100c0c24d938962348c189485d812a21726b5c5f319fd1db6020803f030e1db45e84d63842607126abc11b17a1353607c812c99ff182c2cd8d4c97a333ac67f85151a012f3e25785df061d0d5e3078356979b046c6a48bd1179e14545e64d4d8a463fea6a4c5f50236402a6a2caa30b362aa26a0cdf714cd34ee3058aaa9a6f084c60b4d2f83ea089a173c2c105cd34a627f90909a3b11647da465183d6194268dc0cd2189344603490a89a1b034c1774d058076415a67cc0cd1f5d33160f88faa99870b2c7db4cc188c23e72397c2cf0e5d189e0668626997f07b48524cb388c24172657c2d720a532960188fa685230b2c148475b819e1d6a3acc4590eb11d5616687548e9f00f43a74c9f84021eb2449c031112505860fb8160992f166c8234c8984063c3a633c2071dc9319627a901098c707ec72f474d80721d3239ac0c10e69137e10084de98c30e5c2154c5f82d638d262dc5510c35313e0d484e8988f06a461fc4e7186f17b41b04c3580d601b47e64c2f88e63ee2615c24b055d30a60d48924984b08d41364c2385aa09ca60ec02304a91b5e36b8001001a3e82130cfb104c1306e3028341182b17ac2b34c0f8a56150a606c15d1e153026065861a980f17b41a04c059cfa014a600c2991e61186e7d8861a8a1f11dc103850e97fb08cc84d4bf39be624ea5f7cc0d194a34ba5f5ccc918a92fa630285290ac12f9e039833701fe3f6c2f74be19c760fbc60247d980561f625eec0d50119249624f84e69163080480748a38bde3bbc438c53500511f66060903500a11eb623790ee8ef71dec3d689250492249a3d6c245048e24d23bdc90b1236092c486470181c608a232bc2030705189616a826e8c3f0be470245698aa242e204ac701012a15a41f78041007e30422b4c041007e02545f387010ad20fbc8808c068ad31c041f78569012a010401f861f17ba070c1058701021607745fe8c0f007e01040218c09008a171c2b2854d0f59187e01f8095008230045fe8c0e8793073c04643c7892a12b212dc4f1093212b204acbe7069a1c042b48be70ef6305430f80950302437c2b4870117ce1dec60a861f17fa02561f4818102ae03b4059803f006a006c12d83bd08660f1c32b87d918c230945f5806f07260f2404a80cf188e3b146178d630a9a00cc11786248793078c22c806f01da02cc01f83c9188e3b146178d630a9a08bc74782c9187d0f260f1839308b201bc05a80b1007e00d41618c51079212f437088b118cd1f661f481570302096c00d83c70cae0ef421980ed016a02c401f803518422fa45f78be08caf010c01f8c3718422f8a1e3c3e900360ef421983bf095603b4021803f00620f1c3ec8c18878f01dc1f4801b077a10cc05a80b1007e00d41e38c2518460e4c32b8871183a41545f981f10a2230a2438c0450086172c2b288a28caf0b0c1688c1d0b9630aa12dc18102ae03b41f48043007e00d400d887100d200c460d8c61186e309422c839303c6070c06183c708660eec255811f189e195c32e861904b61d3260dc3e9186a0ee48764c17a066147a5f9c035078e00c403480ed007e0f245f98c1a878f00c403480ed03c6030c1e3889290e306040ab80ed07d202d40588043007e00d44388c21186a2fa45f08be308662fbe03784590726078c2e68be5019e0b0c62883c9097a1b845f788b19f2a1042438c18102ae03b4021803f18c230dc61284590726078c438813f0cce1b742a683d490e300fc25e90db18cd187e60a877b17ce06040ab856901da1c0408583e9016a028c021803f0036316c30f83bb085212ac4388c37184a078c60b8c4711620b0c0678beb011a075c2708c6708be12f48724c178c3e0fa400d83bd016a10ac438852b18b63054059803f182e2fac762854290e31c0423f8871097a437260bc3e90036187c05a877b077612ac2148c5b182a2f9c0c081570e0215a401f8c65116300c426880ed184a078c0e1811f0cae197433487cf0336319c2708c168c3f0fa43bd8c5b182a2f9c0c081570ad203b43808043007e00d4219844918c6317c6328c37184a078c0e180c311620f1e32186411d2e0f2409f809d078e187a632cc150ef62f9c0c08bfd21bd317e60a877b17ce060401f8c5e98c700fc03483eb17d5317e5f58bfd17c1316e2228c3498a3078c0678e948793197c1e4864c989f03b438a86571b590f261e4813e987312a42f74c0d838606f464b477b8e020fbc3bd4bed8dbe16d2428c20b0a3d1dee2b487010216010401f8c0d10a2061c5f683c90ef52fb6606803f0ad2042c4288c27008630e438083e9016a028c01a8c51189e30846318bed0726) (ReplayFast.packedGroup 6 0x3504556438d9a7629cc27e85f508122a942cd8cff0c2e1b3c33d8c3f03220c041ad836509fa28541098fc505360e3238dc4410e3614fa4aecc4716c213d44ae84f916c3311c6a489711a922e2c6a483110c162a4c5a98a430b3a01e42fb86170cf62d8458c506d8b523cc617085ce9a93311c6a489890622311c6a488cb1e620e5c215846508e241944c5860b1256167c7f0c5f5130a17ec7e54f318622311c6a48fe11252182c20489631e6226027f0cc471fc141ae17c830c9fc3182c7f050478496325a798c59d0bea1d4c3938cff0dd61c5c220829d853a325a6a4c3111a923cc482350558746427268fcd1f0c2d411e2048d3b208d352618890550c1640945b6859d14b601e46a48191187d419687d85650b9e2fa472c505d848243ea82bc4950322139a67ecc3f19fa289a51ac59b146941561888a090c1617d450a87530dd610248028a889413167c2ce8a08a00b01e42204b61987e06447e24a4fa00a185a51bca4f0b46168451b4a4f949e16945b04a358b3e167451a50539bfe0aba823c5f514222a1481cc5a5206b01e4819c7530dd61102812c11b1b5d0c461888c3f0352408e27a9022926324c42e7502389f225c2807c4f509f2257627b895c8edb084c77a431186222e2c623831112e21db41888a93163217dc3058b530b3a400e30b8ff38d661b3c1098ffb071e0bdc1708ff306193f8e7fd86169f6709245004ced8492270260bc2e105692f9e2ce859b161525de2ce859b15050c466238be70eda311c18889769637029c1788aa9811a0ae24bbc98b0c1624ec52e8f470bfa25da52ec59d12c90c463058aa90bea1db41888a5d161a29c42ce811b0ea61bec6328b1a94bb182c539811b20062c3a188c60b0bea084c52e8aad02362db42ce86170cf61acc7fd81cb05ee01dc7f1831094bb3ecc109860b0bea2a242ce86170e4a305c3a1847f1bee3fec18383010612207c6768a5c9ff719ec367821306c20d6c0c883651f8a0e3403b82e105712aa66238aa917cf2efc4c48b271f662aaa554c5f50eda311c204860b15522d8c5f389811ff6258a5f3cb630c1617d45f38b211ff62c325f3cb630c1617d4109900f0c2e046c367867b1ac6072c0c8807706be0ae41b28be696c716742cd8b62a01f182c2fa8aa31a8a2a1c7fdc7530e6e1bac38c84411ff6325a7f1c24105753ece7d982e11fe63f8a5f3c2e107192aa6305876d188e2aa45f38fe19fc2402e2fa87531f961bec2ea84ac9fc316742cd896097cf30fc0c8860b02362f9c801860b1616166c7f050038b3a3f825f3c11b17cd3fee120807705753fce12082b49553182c2fa8a89154a2aa454c4feb899236027d9c11b1f663f227f1c11b1f662c52676c0752111336e66d8ced037e321a7e4c2131cbd3dfe25381b109cd3dde35886b30df6185c2ec84ae9e8f17dc7e54f31823636bc5df4e05a00612c26d7cfb31b5d2f9e7d98d569553125c2d08cd091eb0c0480f48cb873a11b421548c98bda0d72462caa31ad62aa23b6cc470d971db447a8e050d96111c3b68dd90812231446589310b9e0bcc1788449044e0e0c58f82bb0602008c1da854106c201842648dfb1a9a2f9c2f78325119124c603a847105be3ec2465c76d0d96111c7028931118a0d946ec807508123ddc180837706c23ec458f81911e623d1c6a6847101fe173c1708449057609041da80610992061c1c486c90d561c141898fc10236045446548c592623814365876d088e23141808f779dca0e0c17885ce918b111c1b08dfb036a3d1c6a6802501fe10c405d838308920ae415d83b50a8238542f78325118938163b68dd900ea0d6c18383091efd2c7e0da8f7695b30be424d8e048d971b2c3b688f5817223d2536cad91bee2eaa4bccb1f1bda2c724a7c30106f20d6a498c76d11ef10244b646cb8d960d7c1b0830706020e0c17888e984aa0ad2365c76d081206440da8f471a9a0c241ad836511ee24c4365860b1632253c2cd88e8929f17dc30b86cf1caa25c2498ca8d126229b247bc409004a10c4243896d0bea008c47b860b129e3f8c1708255057601dc7e48df10712166c36489790e0a3f025e6c59b1be1253e30585f504aa0aec03b8b230b361d4c5e687091f82253a7e4c2131f8a3f241c64fe3983a0ad27edc3611f6f0d6c0ff81b48edb3edc2238075083a106461f81b1035e3f6c1da8d4d045613243b64fdb9e2200a412782b49f9319d43644fb79f6e006412a84490575111e22385cd05713f0e1a481849f7b0be48734fb780ea106461f81af1f6b3c4422482b88eef182c291859b0eed3ec6788901b0179212e61a884a9e63029479849ef8afe15cc4f74faf81123eae7d58fae962b2c543044faf80ea37d425c8397024a00a27d5c075072e12dc01481a503b53e9e2ff8ad49f3b01d47bfc39700513d8e05c83829e8f07d41138f31836a02a401284309e37084c5cb906517453c3e2f885f3154536b61b38dac9e0b02544354f01812a21a2426c0951099219e04a88669dd717f47e54ee183fe0e0276fc7051fd53b66012812a9d87022480981d90216064418785df09b5123624680bc9bb3006c6ec4ea185c20e3a72fced90c11312662486090bfa2e5a71dc1911f8138d65da8de78af627fa6f0c21d0179375e04483af1bae376605a84309baf01d41d78431005202a405c81a503b6076409082289b73)) (q (ReplayFast.packedGroup 6 0x24e430b8029060e3fea2b5c30b021e127c2738f7f185215ac20c841d035e01d427c87951e2200a4223830710a51e5604a83b30f29214e498835a8ad70c2c20c810f093e139c0d78f7f185215ac7f188530b3601d442b8abd1f620c041bb835a90a701d44298fb49fc730a47f183b3124615fc4ad4fe38be2182c7f986170b360ecc4fa857f167d15ae539856b12752c6e78887770b52173a2b5c5f1083a01d4305881f154a00a42cd83071fc50c2e087849f09ce0644614856b06162f9c58d8b2897cf13e427b89629637127c4c5894d96c6182c2fb87530cf2358c0858111097234dc5b6890908fe131c5a4430b8ad6043c6148b1b061625341858be7157933b626384b8957b17dc3058b23157a1c9c17c8e4919da0c32185c10f18523b0c185509188ca11c42e7496189ee13e44b0430b821e30a4305830b0bee1c9c3a286171fe637dc4a3494d89ee13e44a64b1b9636412e591857b13812c6e6148b1a922f15ec48b4b1b96363b0e27b84f912c92d9627b8b6496370c2c18085f70c161c94364835b06ca0e2417082b9011a02a463049778c0a228a2b5c10f185225dc78788cb0c1610245448aad14e624ec55284ff0eee185c2d48b1b1ff6179c2f58307060215ac2b68aa6838b17dc527410f821e07145c54e0d96fa13cc5a94c498bce159a4b3c4ef09f2259a56ccf311be1264e2778ad8838b071470681c5021e264c6eb8c49171938d671e906508e20ebc2184c49821e071471e8397086211c48328b87076a2d862b98b349327043c4c981c516c22df420484ef0b36182c2fb8b8f8ea61c246f68b7696c3043c5c14a2989362dd24c9c10f152525762d187248e73125c5c746f5849609244c9456b84da15aa365c1151629043e08786f5038a1b2c71e8739072e10bc218848708e2419427a840917522aac5df898917762c9c2fd8daf0c12042c3a1874b0e0a1b3c7e0819103ae16341af4739976a18ae27a85f517522aac52c8bbf0c1a168c31546cb838a13d439c86cb1bad1ce60878e35177d0c2e2ce859b16c9043e37a81c5021e31241cb84311c7a11c4217848720ca02e405d860b0bea102427a895d0616296c5d5859f0ea61c245b0430b89ea102482b830b0c1617d47a387530bf617fc3848adf1d863f02185c4990c1617d4204859f14aa28a449585270bf636bc304810b0e861c1439c8fc1061606441af81d706ca082c82550578c1629345d2859f1f6717ec7a3495d876a2572624cc49021d38ee24c8cd0989313d436581c51bad1b2e62486ca9baf0e5c2174c49838a375c044872b849e0aea26ac57b13d906666f68a98821f1cac37a81c50812312471d84f50c1617d40878bb714b6166c125872706fe3924381906b1f823b0c571410f893213d430585f5069e3ecc2cd87771ad6415c1bf82cd021e1c0c26a8fc108c607b40cc86710e1615b42da4fb38c1617d4529859f06fe3d1c38185ff1f822b74761c1911ee938ee27a860b0bea2eac5d18a4d0b3618ae125862a989313d430585f506222a7c556909b06fe0c043818e3a96c33f040c88f8306bd1cae30585f5038a1024848872b09ea1b2c624908b176e2ca45d582e10b361c9c392837f1c921b243818b611d8531260e286cb01120aec12085f51892166c305862a98932e8c24c8c488e57182c2fa8409085a113c3958bb717562d8c27887270e2e3ecc64b472b869e1cac86150c5822a36ba395c2970b3613d430585f51ad61c9c3bb8e490e8a0b342b685b50e563a4c76582311be5430e2fa8ba316ca12647058503172d42465528aad20ff15ec4d248f783220d7a37ad07f11ee0714204811b17561bd45cf507f99fe23da82bc60b0bea4242805c30106c2253c0da48e18226238271dce3b06c12c7e0da8b1e91ef071427e81bb11ed2c7e58f835e9fcf12f46424fe18bee4202693cd2709613f4e124899a97e702a423282f50b9d16361058fd28623166c2cf8a0e838b07141888c4712e10c460e28b19038a0c44204858d17e5398e7f385428e470d94731458d8bee2e2c5218b8d0c16167c27c82130c2e1cdc393907f0d9e1acc39187450ba60e3c2c682991be52fce0e28a92871b15ec4f241c586220e3462381c50bea24ac4c5898909ea182c2cf86170e4e3f84359874521f609045f9495d955a13d480544af8c0a0d020e2c3112186046c0e284fd0bea2c9c514860b0b3e1d4c37d8c6516390716861831112ba296c109811b177e13f42fa860b0b3e185c3a9867b0df6071482b84aea1872574556500b9a7617d450a8aab14f6167c3a9909b0df60c042b98aa70a5218141e385ee92bb13f4812900b15560e344ae859f1a76426c18083b514f615cc55385290c0a42e61b084e30bdd402e1888a1499a317d4668438da0162efc805838d06222edc62389391252092c2cd860b0bea13d46a4500b871a402c6238988a153092c7decfbd1bed429612582f921ce1822805c38d214a166c30584f5201542966238982a13b13d46d7509b8bea299c2ff84f51f95352639b8719192d33f606c85ce871b0c441c68cfd19fe2efa67ec311071a352484d860b0bea13f42cd86170cf61c9c38b811b208e33f284dc11b0c1613f42fa8a510b3e1c9c37c8c65172942462cd8bcf8e4e392437c8bce9a930c441c68cff89fa40921c6c38d15552d86105838e871b0e3469d84fd0bea2a942cd87270e8a) (ReplayFast.packedGroup 6 0x2e7238dc5ff15c117462fe8f4688471c6c2e885db20ed045e21181171bad191e52c85a31769108e03f8aab00fe043c6148117093e139c0c88f7f0e562efc24f84e71852262459381910c8e042c0888fff18c2108c48384c70779191e27c89791aae191c33b48678bee19dc33d8e490c2e176c187472b80ea0e5c1db842b10ce00a4054808d0e560edc433839700ea00a4297849f060e17bc2fc8bbf164e262430487430cea13e45b5881114b125e627c8d62822f01fc08783b30772045a0e2c5a30389045e5df8bb50af22d1a03fc11700fe375a0ccc4ef09ee2d6a03fc07f03322ab2462cbe1169106660cc89790112045c2fb807f0c1625ec2cd82bb048223146a4497b92f6043a4bcc10f00fe045c4bc497b87722eda0e2c24b038925e62fb860b07722edc2cd8523118a1c9c52d824b061523162778baa8f67181429a85ee8333043c03f8117033223143d9496d9bda2e7a3d9c7b30bee166c30587270e2e325c12582491331066608b810f033223161dc88c48f6713bc27c897a8333043c2fb807f022e182c20483b917422944277859f06fe1c0c6f68b9480ff045c6eb81170f6601fc204891712da166c2f8860b153e0dfc381819892db009c2188487154a38d41da88f7954e15cc53d47b3821e045c6ec88f71f5e1eca4a6c301201603e41b048f7821e01fc08b87b3077223dc48b83110be2182c499ce6d14cd245e2778a9e91ef37641808361034a3e723d9c07f022e1eca42ac0bb1ec51ece204896d09de13e4499471b8be21c6a3bbc5f11f9501fe08b807f1bad1c2627784f716b9128623f851680ff1c24087811700fe1ecc47b84a107662152250c59b0be23764305807508121ddc39385a90e2e15b4250839708920ecc7d58c97086215e4120824b017602e42e982bb145512862f885ed09420d6c2188365090e2b6247bc4ef0af60ecc2bc89c48f6714ec46288f70c16166c2f887270e8a39243d94709821e1c241dc8b228e1301fc08789170e1202241dc908b05760b841208255060e0d6c1b2904907111c2608b8709021e17c4305840907722e8c529859f06fe1c0c6f68b96926317ec2fe8b9a922f043c1dc89828e131c2408748f789de25f2384c4ef07722e8a2e9c023060e228c1ad8605070501fe08b81bb00fe10b421780bb0172009458f407f8ba6045c27c85f10c16166c3a98709081225e420485f10b36182c30b86cf08660d3c72a836511ee01fa2e9c1170ba6375a462c397089210c415d80bb017222a660e8b1e903b17ac1ad45d3821e13e420483b90ba51e5638886088ba73c6c591430b8e2e14fa08bc10f093e139c0c88f7f1852045c2e9879517ce2ab418585f70c162db42ce87530cf2296c594898b102301e47e24795821e0ee408b45d3822e043c2e983b9021e30a4761471b9e8e1c9c323c5d71b45174e08b810f0772045c2e9810f18522974465860b0c8e0e5c215846508e241947a385fb1309191e0878c291275174e46581170c16174c32383970856119423890650c1617c43938745164a17ec30446478be21c943648397085611c440845d38b3e167451d8f7f0615111e2fd8b66861731841cb8e2d053b14bc1278542822f043c22381171852262a08bc4f9022d071e7128564822f043c614830b093e139c22381c7053a174c1d9811712b215f449041179652102424f84e7086606441a7807f8b3617dc30587270ea61ddc6b587170cf20b347e28d63022e34dc64b80c704964084323807e8ba70a742cd810f18520c2c24f84e7088e071c2fb860b0ba624a437ac24b1a91174e087849f1852139c14e85230b360c2c22381c70812174c5868a2700f2092c38d45d3821e127c61484e70616111c0e3849f09ce06444a6429d888e2eda0e3c1910812284c3ca8939154629c46a28f0f0c161c9c3a988c504261c5c33c829d038d111e223810f18521bd42e983b3103a15e44ad481d9852260a37ac4f9088d174e27c896109ee245a223c30b021e111c37a85d3021e30a445485f1103922a62cd859f124d174e1d985d3164621562bc8b068ba717c4305840910aa1c9c72487450ba637cc1258579145d174e24f84e70322182c2f887250d921d4c33c8f4714a6174c1098fc51b320a6c1c748558b36214e2cf8a528deb043c614830b088e1bd42f88a35103b182c39387451c92260c3d9cdf3049624aa37ac30b088e10243058a350f6620742f887270e2e1bd464b481d8be22c2c81a8a248f6728d42f8810f0c16102439387530e4a39243a286790d921ecc3bb85a91023084c1c782e118c211942e747b3893e139c0c882131f8a0e3c6f982a314a5111e0878c29088e24ea2b5c0bb17e5111e1858311021e127c273834f088e17c430587270e8a127c7bf8075076637dc2b5857914f515ae4088a7714ca15cc18089771541111e18885f10322182c20487270ea61c5c33c86eb0ad63f1422387771ad63184166844f0ada325c2da903b204115ae53590051409111e5418079141d0c2e087849f09ce06bc6148075061610642b5844709f21ecc7da479589f224e2223c56b0616106420e810f093e139c0d781911efe30a430580750812111c3ca85f7103a2c8442a8b1a903b17dc03a8409103a26043d98b1a903b17dc3058075103a166c801481d842622a4788802905720c1c03b835b1f8a0d9433c8e5a8f2b3c3c6a2881d14e2)))) (q (q (q (ReplayFast.packedGroup 6 0x2eda701ca5b1c062efa533c5ed14cd380e6ec8b8d09ea2ab41258b4e9bb3168c2cd8a569b47085c77a470d8b4617cc3868a638496236a386c70d1cda298a6ccc57b1359293e3058a4e9ad71bfc3a04d45849635126b1c4f509de2df26abc19103ad352618483609a8b3f4c50a4beb848a0b947014a678352299c7f44a8d89ea13bc5464b8f8c1a182c524448d88e241542184485890a12325b3c0451e552d86125908096bb41ac12289f096b706a45ca4a3789de260a51aca35146d0e7e1cf83e6969f182c2fa8d4896630b748534aa3897a33e2383c5fd0e0d10b6237842c953b085c83d4a9b8ea20eea508cbf309d50ba60c08fd085c70ba4171809e887f13dc27a8a7c821f043c508843e952f182c5df4a118352311c1b085ed09d61cae1cb85d588de10aa21fc10f087e2a042ea8da114121cac54e870d1dd62a52395c43f021e17545498a811421175608785d50e562eaa542c2dd04d9206617c8ac68e5710fc54085f7154628e439545d5821e2a1454b843f150220642fb894f153617547e54a9b9032253c6684a97887e2df2542c10f150a10fc540844713052a16542843f146218342fb8a811716103c5c74a85887e2d4a540c4f51c1929ae7228608946328c42d2859d147d28c65a7859f146128464c18a0994122d745084a5583ae076c06b808e946728bc2b98a54941f009c1dd49df8a5240724a7c60b141d236e55086b3061a176c2eb8fca903329ac2ce859f14651fbe5b087ee85cf37346ea845d05cd200e37e86fb0d661d246f947ef966215fc4ef4771860e0d6a2e9c2f90bfe0c62087c10f188e06a451385110832073661b84ea821f142421f83b509920ebc3b885d3021e0c040e690430ff60d6c46d8b1e821f174c0858509087e043c3b883b509921fbc54b8b5a8fdf1fbc40141cd821e0c041b081a5039a04ac540803f008206322e9c771076a0ebc21f8ae10ba61fec5858b1f10320d6c46dc3251535174e3b883b50ba61fec40cc43f076a13241d7881916b5174e284843f021e1dc41da84c90602253c1b085d316ce2a1454045d3887e0ebc570830106c20694254835b06ee253c284810f076a1fec0ee8a81163e174c22590b7029e0f8c5f08beb11b52a2e2788a8a9537008c254896c90bb2c2c1ad4771887e0ed4264885d15360d2c5ad8017007e010405180b1012a04ac1148beb0ee12d6e590843f076a0ebc5858b1f004614bc254812b0bde2e543038e63034208d41ad85d31dca02ec56cce330ac92a6e42e8509087e043c1da84c91e0a2a5e1da83af10322a6c58f8349152d2a6e03980ab015a0e0c1af4a97860e2a5c1b08ad9202e063240ccae116160d8480b834910312176284843f076a132454d8b5b002e028c058812b045207742258bd110ba025408a877096b72a6c18090430a1210fc08783af163e008c095834d076a0c045ca81a116ce077485b8023029e0ebc254897707c62d6a5b3c1cf0452123c2264b5b899207742258be117d623c254dc509087e043c1da84c91e0a2a02542c191008200fc0c381cf10ba025422684f510be218423d8a9a95030c0482183af15022c7c70f896d150a0c0482183af163e25b454b8ad906b60cdc0c64ad986c20744709844c952f07341b04a8186020ed41d78ae1163e008c29784a90bde2a04542c32506b52a06180835b066e20660c58ad900c1202e68a8d8118aa36c46a987651b810b9e6e98dd51a2a37246c08db11b3e37340f882e68ffb17fc2fd8ade887f10fc24f8c29035213ac26cc46f147510fe1d883b9085e10fc1db850915022e8426c81910d5a2c842668b0b1bd2202c40c840f0ff91ab609386ad011e076a540c43f076e0ee426c819106c113665d08b5b1a762a0453d847f150a2a5454b840f09b12a1628b8a9b0e1e283454e85a50be21c92540ca8114fe126c5ad8a85150e2d9c50485f11c0d2a6e76785031dbd1c36306860b1535136627785170e1a13625f9c46f0a212e8654f850315312e6e1a6833b0c0d2d9e5428b6715012e5655e835d16d707e40eb4b679d9e37f453f4b5d8b4a2a125adc4f709de2a025acc07306bd2c8605080ab0452338a58fcb0b00522c6e0d2836096170c1c184802895c301cc03881da95b3087c0ee80d5030d2b1e2fb8e4e957b075c0ed80d704512a8e306860b174d2a863a58fce950713dc2778ac6887f10fc536c49f185206a4533c4eb08de289c2884a3b877231824b6c3070a5e17ba21fc43f0772111e223859d0dd3167c51d444794b216945b5443f888e0ee43848bab0bee18341db83b90e6e1ba45df8b6d14b62d24207847f087d23ce306837f0e06140c6f68ecf20f6103c0c8820b161e075c10b812711e51cae5b68bbf06fe103c381896c888f1cac1dc83b1076e1c242fb860b0e4e1d1454184471542228482b8a6714d92a8630585f706fe1c0c39b86e9081e110403b81db03223d1c2ea84da888f17dc39387450c2e1acc223905d1be52a0e0858422888f111c7a3472b8bee283c5d484ef0ea61c4c1dc83b716d62d1c23f84ef0e56145a53bc0391d3928e653b859d0b3e28e253bca570b4a2da2535ca490b4a2d62533c3010a5218141b085ef00e637d41348a5d8ace158c515c4751c65289e103835e944b042c83b4a0f8c1a2ea2502c24520d527162ff8f469307183471d497b8e4a241e364838e85470a8c189472b8a06) (ReplayFast.packedGroup 6 0x3084173c5c50b9d0876120807107c63ebc10e834d099a38340208043016602d42e282e6843b3ebc1f188a500e2049c25c821d1842124c01480bb017209bc1c087bf1cb6075c0b5833b1306298a3dfc4e5069205c41748181062a0c140c885ef0bf2299c6258b571496286c3df8bf9051230625fccd73097a3422525ca4b1ae12d5e13f8bf88f7f253c3848b56843b3ebc45280710b9e3f3c60589830f7e00a472d81d7043a05ac78f833b14c5302e7e784e5114a0d240b882e9030206446198a6697f30a046228c4318162fe42a680ed198930ce0c88fcf129e0f8c45280711e0a286c3848c4b00520c140cf85ef1e3e17e45ab8c3b051209fc6198c19870e306261dcc3b05021e2c28a8d749877310c25e8c0a96af2d5c5cf8b9d153216747a34a679896299c6bb82891875312e4f58a010e0e27b2533c27f0502312a531ca631f6a299a3dfc0950f7d3f3e16e826e9f6b3ef45004fb1964e0acc0448ff904823ebc2728de09ec72f847b14faf8a1213ac0d1851108ee11a42e74f63966a2d1c5a48b2f14f617d427a859d11b538a62ce8e28961f00ec88e4a1b961e286c5944b27811201c47368b2720120e5c51d842f016a11bc24f84e7034e398a7acc52f0a852c9e15a85cd056a0bc459383b11eb2393c452807107c613347d781d1069a150c2978e0d04de02c41c08f629f5f12e42f485429b67127c27581d11ffd345e2ba89fe98af360c62b8db31a2e1cf46aa4fab88fe147a7b1cdd11b9a36046e08dc918aa375469a82d10aa207ac3134f599c9e020c03882b505e22c9c1d881270b9a150c2f4852f07c63c6c432c09510c93c6e0148f2b1e3611e2795c029017a08740cf81d69e3714240d384ea964f02241dd852d0a852c3e5948ae7161e2c9c2f8860f09ee16747e54e538a12394c2884edf88fe423a74ec4f509ee2d4a736ce4f2125396e0e780ff030909de14182771861394e0d1821d03ad393e2e482b499eb33d44504d1d997236c46e68d811b923154062854d00563472723c19f024208740ea4e3b9e0a3832432c7bf10ca15d44344e0d9bea00a409284b89bc33784701ca011be72d242bb8bbc9bc31fbc6f0825b13da15d45d24de18dfa1bec35987491be6350653d857f134931060a48186974f08741044b9b95ee3aec5494b91811211323eccc550fb232e25c7c5ed06790d5e2fb835696c32ca45928573160d2b5e6e08db1070e354a480c36711cd23fe480850311fd2b4e6b790cb18811b5e01e86d6957f03ec07e85ee956702a405c8228953f12e40c081dc951b018410f80629507087c6f04a6d83f20e024c1c9831ade0a046204a6795c62b0c2b98ade94c72ab452bcaa70aea2692526d06b156523ce295859700ea11c42a18397049e16e42de826f11e610a42e482b9149a020c01480bd034e129c2738e21040a07ec85f81d70bde04845cd4a4d917a1f6c2ba88b294970a246194a498c0e17ba514c51109cd28761198650943717ec5924a17808202c41c0833a941b129c273499386ce3d624c1c27f051230c2499c5f120f1245e2958593122e06a461f835f05be081c7c14917913e14ac2c988f38b92422a46cc36106b60684772489f8a56165c2c98471215910b6216807e90e306a42754853869a0cea38dc0a7014a0e0a386c2d707051bd630285628c8f182c5c5430b8c8202020ccc4991451043e0878199176a0664087830b09de191c5368ba28c8f13d40cc810f17050c2e185860b0332043c429838d172d18ae27a8b82871b17c4775430b9c1a06660cc838d06020c2c32386f50c5613bc56b90a9149118ae1c681990616191c37a830105ee043c31585f315421acc186824b171e286a37ac30105ee17b40d48fe909d611bc37a810b0e3641da323c30b0332376452b8a9710e22e9c2778ad286172aac0ccc199071a0c04438830b0e1a227c27786471499227e44f870d90e2245c1c68301033221c4185870d11b22832386c87103320e3418089330e190c2e4388d630616227e43881990b360e3418082f71c76285c2cd860b113b17cc5b0430b90e20664305838d06022a346a04199955a148c2cd860b071a0c042f98199143a29143018a671326292a0cccaad1c06148c2cd860b071a0c2418385f304960c2c39384ef10e2227c44e8199075a00a2438ca6707191bd60ed844918c11abe29988708ba3166c30585f30de90e362e8838d0d5e23cc4c14a1b938a286a523c5a315a523ce2778a590be6168c53145d1871a1abc4c1859b09de18342e8859b11e517462e88a46942f18342e889c5142d23ce2f98a62871b2aac3578983071a166c27785f3153223cc2bc83b314f523662778a0b1406140c24d8df70e0e1d043a481910dfe1c4c72385191ca62362499c59b09de18342f989328d5f043c1c68a6d0c562a7c4c1894f172217f42bc8f4716720ecc38446478e1a191c29185790a7e2a0c1d98abe8a7f168c12582f9061a1abc38c853e9c8b41bc64b46478c8e429456b4e3b8c8e1c345c78f46953f0e345368a9e95a717cc12587270e2e392418685dd0a7d260e4c18361032213bc3068dd90be60dfc3818ecf173d260e7018a6d1755191e2fe85ff15a518ae2cd8646871b380c2f88e35129e358c1c6862b0b361cdc38c8983149a411c54f4d418be2166c39b87190e4a1d0c6a089c5208e287a71ac1a906c1380e7018e0d821e)) (q (ReplayFast.packedGroup 6 0x169427b860f1931095e451849f0ef214ac78285430482300c61382570bf218243a186ab19be34765448ebb15e1337e2f885a509ee236c7e5860f14d131162048f669147228c52d4afb838e0ee444f4aed8c1a183c57d4ad9893e286e7ec84eb0402286c6248510953713bc27b8aec8ad728ec238856a95170ec47b38075161638d444f41c7838e2b9c545810f152e2efc5568a5b171a2804581859f09ea337a545c1c71e0202142958f670a86102403a90070842106c12085930b7a2ab45c68d6317d62a2c0858115032207545418908933342c42e74559840e0d720e3cc45010a3c144cc90fb0a522a6c1d78c2704a208d40e3844d090e384c56c8df304a208d400f8c0304ae1ecc2ac84c906923472451c99b0afe28ba0e3d0fb1536094411a801f184e300c12083af0a523c140e384451be6228c4ef85590692312c2648dc907d637424ccce3b13313b5627a89e49cb7076476a81da9c7731142958f670a86401c12084450842173c2dc8de09c5305dc1a64b0989ea13dc5844c45989202146228e291aee2662714d0fb075e094411a8ad90b96113487d8251046a17240e34db38b9a1132622cd77153626664cc8c451b4315fc2b989fa941b069c5064c49817631226bbc52b0b92164a684c52b1a0f16e42c94a9b953643ea67ec1fd029d332e5938f9a989302a417a4c27846e0942601c02304a12e565ca8ceb180605746654a8b971a2a2c5d54c2181da04fa608c5bb21592e565ca8c1102be341a5cac15902b6309a5bdc3a3085123ce29588f28c5b18b41864ae78bee3682514c33d02e20d12510c2db04dd263616f85c491eb067c0eb81f70211236625e905a90d32c0c1b38ae290c33c1401442e79c5a00a424980b305cd217e25381a705d21ce62ea84ea85d31394273842b034e38b210ec1990e722dea0d1c1a309cd02160388085043a0ee41d882e909b2217c0878efb011e16e467e485fa1f6020c12782b31ae217042df836111b206848228605219113662f390c916150ba610e83b107720214174810f011e029405484d908523d9a26cc1a9093e28a2174c21d010a245c17484d9022d0ba60428917010608741d883b900e20ba412782b310be173c6108493161637d4405485f90be0d841ad88d9034a0ddc71685c490bf0c245738b0a85d30214041821d07620ee403885430bd217ac2f1852f1016124c15a836106b60bc42e481a11f0e0e0c13782e90681202e05a8e2d0d5b383409281a50212075c0b58b9485d301c41a683e31c76049c17484b3032206a478d852d812a21a442f870710c10876042821d0a5243ec8048f67021e0224041824f05660eec7fc8d71072a23d42e088d904da312210ec085043a043c8048f66843b021404483bb07324024296854310e209046f04085843a43ec4528071131a0a5c77d8d09010a0ee41d8808f0146029405480d701b22c9c70685cf004608dc11a85b9147636cc0dc8a550d5a12d41a687b302aa202a042ca21077602148048d09131a0a5c77d821d21f614a42a288a500e2094400c82351c520bd42e785bf017a077c7198a5d0c0a0d246d88dcd18aa37246c082c31ca128864c68297043a1d4487d498d843a01c46848d771df626341dc83b1011e028c05280a901ae03645938e0d0b9e008c2dc8a3b1b6628824c6cd091aee3bec10e852921f6094401383bb010a38a417a898c9c53009c05d85c11c6641924c6c251004e08d44c68df38bca29724c6c251046a08dc12088a50f6626326bbc21d21f601c41278d77076238ea6bbc21d21f60acc0418089049e35c42df84930a5223cc12088a507760e545f08b4914f62d1c5978ae90be20bec1868e9d0c1638a2684c21d21f613241dc84b71a123bec04780a5015203642e785b91476295412880230372286c7ec4d09899212dc1d883b9043a43ec041824f056634246b84d758c0a35ce3df85ee9ae3173c24980bb08ce15945f4826c9a272b8c5df8b6d1756103c6894d09a1f6020c2df85c1049e01c42668f051e5529363848a4d189729ec7de8ac2949b34243a18c4b0d5629345344d099bee15fc4da4c4b8e861d2435587131d763eac5444beb955a364c5c64ae79c5a02cc2e2421d843a0a5c77d8c4b0772023c05480d90b9e42c42958f670a8642bc1208251093e389c2fc807717d637cc30487430d361aac57382e5056215fc2d28b2e95cf29cc75d8ae69897087414b90091ece342406c808f05ea0ebc05d84c9052e3bec1f088a51895342610e82971df6173c14b90091ece42c404783af216a3bec45284c918972f84622cb35168e2d1453d84f50c16167c7d98b4898872d142ba89ce938326d44dd8367138130ee2d28c3389ee11025f5c9a5139e26ec4ec85f70c1e1694619427784ee30b48658d6095a72b4c5b68b29155a28045d585f717d530ce27b8ede9833091475d4c0b86822fe608185ee96af096c4f64b27814e02941c04ad789ea390a569cbbf051a2c0a519c3eb1ec9087610e89999466296a4c6c349130626344c78fbd1331299e2f887fd1f951efe18187be94c7010c0598a16944306e4356834d1a6a2b5c6cf8a211b81292e0a3818684ef09dc569421d964e0acc2a0821d201223cc8488a3a91e723cc2c94a1b8a12127c7d747bf860a00a2251c469092508765938f670a820acc1278083011201c47d883b1043a128c6fa8e2d0166) (ReplayFast.packedGroup 6 0x436469084ef02ba14623b0c8910216010c02081270f6a22f42fe907719f60bdc17c874b106a1b3c1a28d4710ad145e448810b1112319437d8749112233ec45e422b8352232200dc01b117900d66e4854d1b01006e42b851719ea145c40f801b042600d200dc517103e006c27c8517103e00d62fc86090e861aac28087b50fee1f6a00dc5f90c121d2c367838f0e921c4c28f80d3006a0e2c16281f308aa179428087430cea1ae43b087150c66139c0c884e5012a02d401f801b0c9610cc215878f04561ed47e28979022200c421e805317823d1a3c7c5850bca14047f485f90c121d2c367838b071e0b140f9845501a600d43a186750d721d8404f86c10d561e3c1b388488f1f140416281f306ea1fdc75d86a11f991d867e387608a3b13dc3924517916602d405888910f1e144442b83150bf218243a586cf0086010401f881f0a2e0e2c1c4820b05c2315c1928d8718b21cf468c45178bf218243a4871310161ed428e83150e821bfc3a186ab02ae1f6c3fb88a109361c1c26181e91d0e145c32f836910b51fde2f185e51fd2212475d82410492150c45545178c121d2438987410dfe1d0c38284ef09361c1c6f68517098601ac2288a768f1f207c41a87f70bf218243a487131016025445985e5008200fc17c886b20ee1e3c0858d1b111114763a586cf0e921c4c10c851d01a60e3a24ec0ed093a130a3c7c041007e131c7eb822b0f1e061c17c8a248fef224445985f90bca010401f87f7104e213417c8d13109e131c7eb822b1cca41da689c6090e861bdc020803f18ca1e540858d129a374384689c20b1f8522ce05180b1045202d402280431a26181445988570a221e1410b8d430a9a356a689c0a3016208a405a834b10ae14443c282171aa93436230822f0e7d33b60c98ece99bf046c8344763824e33b23b0c761186a3fa43b1479589ea1e52664c4fd0961330e6bd8cb9897a360a652d02700a90c6617e83670631309e180835a983f0114021804117f718140e385eb06892c8640e8592963f15747e74b01858e3432154c1eb198505660ac82a892cf13d44b34afb8186329256cc5f71e1d058607b81608c3f17dc30f45078072141a54fc2d31d3d2a3601c8e9094c707947d149078072441239fc5511d4615a2154c1e318410a9e0ae8d1b07da38bc39f801100063e82151c2a30c220a9c154890685471c9439386c91c920a8c1c7495d8be62572526c5f51c09286e279872690cb046c75e485b8cd640da414c2d9209d202e10984f90a311fee67b8c5502b634523ecc3250bdd1ab62f285e7021115ae2f585e3067d14b6335863489b3156c2f744b3840e0e020e3c6050acd06e658586ac810b1f641dc84b3038e06e487d824f04821f641d8808510161364296856b096e38343fd8f01012a3ef453188288ad7076c0ee81f504520bcc15c452d810a071c3ec81b921f6093c40584d909660ec4294852d14c618146fa8d728a5b06e487d82410a5a1fec78080951f7a20a2296c7d9038e021409381dd03b6202c0dc90fb049e0ec401481a70a5a16fc2e08a828a5b1f640dc81c7010a049c0ee90fb049e202c26c81db202e12cc1be821f041609046b88d091cb2286c5268d1289b30d341a481270c0a15ac42d44b3838e06e487d824f0fb20ec440584d909650b9e27b838c83730b9c3ec80850a5a219400b80b114c60d3472d81270372127c42d4865838e1f64405808507620a741738df5005204940ed80ff10b621944b6c2f105712196770826f0675216e54f834c8a5b1f6440588650a59202e5708127164114b60e380850572071c1d88085053a00a409281db020a069c0ee81f51bea0bcc17885cd0b921c0430383e31e3617bc295842e89673c1435642e7838e0a7425983012086245c3ec83b10a5a1ab400b80a305cd1ab66fa86ad005114b63ec83b1038e0a7425983012086245c04282f305e217342e4880b0a5a02c405a809521a20d341148a3b10b6353c64d84371aa1202e1809043114637d41bc880b208914b609381db03ba0f8c0c881a9085e142423c852d150512ce0e38f0506921f6404283b109662c8415d824f163d12ce1d88085024e2b840ed81dd0c0e069480b8a8d031612cc4b688650051286e7128ad88fb3071c04282b9038e286c3ec85cd15b238945c84ad98b9a172483247d9838e02143ec8ad905762bec55982b9049e1c042e688f3016207ec5c88f9d075e28342184ad98fb20d340e3808505760ae40e38063052e02140dd8ad895f707740ec80f902552b6675585c9200e133c6cf8dcd1b0232e462a8dd5059208cc2c48ef690d315344e4486190d22ca23ecc1c70fb2021415c47d9838e021450d82bb049e055c1d78241052e06ec26485cd0fb22e4472d807510c23782569c4872119286e0e38085057623cc15c8e150b9a132412083bb072a3d8a430c1a710c11f6670a8eab18aa1f641408d80914700a40d2835e8bf70484790456ba19237d2156c28d0559095e6648c1f21ae2fea0e3c1c704ae34242b5810f21f609041dc8ad90bf62b4c52d45fb888e17c438488db1a81095e12b810f1516071c1dc88a3088e17ec5008aad16da2c0c2fb824509ee32622fdc3b9088e17ec24f856b14352a2e307860b160117ee2f8894f0e123f2c2fd8aa713f6091446d4257838e3c141dc8a8b15f6228c12b8a01155a2db458185f7048a))) (q (q (ReplayFast.packedGroup 6 0x208c1a588c100e201cc0ea87790ee6133c81288c10f9215d444244cf91821e1c2ba87ae8697230470e807100e607543bc87730be243ec12084cf0c161da43c3857f0f2e0ed43cd859d06951da6305807100e607543b98c8b1926336c2c3811b191a32641a48e91107d133e46087790ee61ec4812888686973bac3d142a180e201cc0ea88c10f561de446082a10696046c267434b86962302150c8c105420d2e3ba881485430a846498c8b00e201cc0ea87790ee623042c3834b099f220c2bd87c88697182c2f88bce854323043ea8d07114e15ec3eb420d9dbe338c76f82a1099e1de43c687690ff23ba43bc88070ede0834670834b0efa3a443fa477d841a3ba4645834f1dd202b4055807100e6044c66683510702323a2d3cdf71c9a37ba267c77d099e0a8476f88c1003a04a440a85a70ada341c40b477d899e0a8476f801d1c3a04a42d3c80f0f1a200440d840f1925133e1508edf00e20074039878d0252169c3be881507720ed4267477d854223043bac57b0f75169e5f78cd285433b7c038801d00e60a842d387750efa075409583b31ded1df627c87a70ee613cc1d9879a8eeb01c403987791dd207543b9c4f909ea1e822d3c2a11dbe01c403985a709de218c77481d509f21e5a2d3c2a11dbe230400e857f1e0a01c403981d509f21e1a150cedf118200746d787791e0206ec0948c9305421dd41dc83b30efe15e43b944238fae38743e842a19e020444460801d037604a476f8c9319160284038877d041e108c63782a108761e042d386490e6a3a0c5fa4781803e14ec29e825519b91df60888efb11811dd6460877d0eea103c3c18e1d0f01324e03a807100e6328466a8d2b0386324a780cdaf0ef23b7c460807100e63c0470e83b91e1e07543d387b10f3618342ce85f111b63ecc12090fb0f5d3c3e76f801d1e0b338c0944f019dbe338c46087ab8f5615ec3c34daf9dbe2304038801d00e604ac0ea87691e0236bc3d047818efe341c2b687809e0301cc76f8071003a04ac0ea87690996334a66dccd51916387405780ad00e201cc30585890b0e336c3938e490626090487d85c49df7335464585870845335603a807100e6328466a4ef98222108a77bc4f709de21da3eac7d511813ba63bc801d02553b7e05580a104513af603882ba9d470b2c5464cef85020a246774e9f8bce17ac2b0444380f2110a3b6c4f90ed9367624d84d692f713e4307821312f532de0df862c9937367465b4c919922326a69bc4f91a6d30562f38c149d2301cc7ba4e6580ea165a730c07500e613a472fc0af015614423a7c74f1e2e32fa72dc60b0b3a13fc3924a77804a12942758a7709c9394e16b836103fe02f24b4c4f909ea25a24bec4f912f938ee01481b106bd38d629580250612164c7b3836108e206c42144e1d80ea3d9a706c2b5057603640464e0585be164a6f0c4e11c39377e12489209b2339843c24d89810e0af26a8c4071aa2361e225808c9ae707bc6104d71955a046c5c64d65822e13926adc96f022a24e26aac14d004609d26a8c0db01aa101a6a7c6050689351e04182bc9a87183c6f843a3874613742184d41867a0d041018c0b029d22c627588b109c920a623b88289a3710846274559840215624bbc7bf12ed0bae614828305d5333e24d8cce9a0f14c46834c8d9a82346c64640fd81f203f42734d4183863232692cdbb0a9a35e2691c2cf04c52e3e2f28b8e98b7118462d4ceb81820152318cdef06ce18c2672cce5050a09ec6b74ce59aca09fc6b04cd999b236242a48d9099b315342a58dde9937326c63e4cd3990633640df8cea993733940df8cd2991b326c0de8c8c8e7f08cc230873e9a3707046924a03940629941228a18940709241238a02985300bc6144d1985120162689c02f00a5340e62a815d1a2933f6139826f0652399a03dc02b00f533d607a813e98b303d40cd4c5788de42b2175cee905d530a6141805098130a04602c54d0c352f061f983de96d30e4c22c83ce957b00ac029435588ca318217ec2fd06a929de10081b2944b08140a942ef85820bba50bc0e11f2d23460fb82289193022c11f48bd957a07dc0eb48b381fe33f2455c0dd045122860528064912311b41ce83e691133efc1e7886b801a004c747485b90b623b4107895290b7085c10988d08e5713ac39584e690af118c2db484f85ba09ca426c503200118be3178cfa909313bc7de853d138920d63a08cfa904f16ec2c9481f884e1392405c1271ca51fde1618c088fb72ecc2d08b688f6b07d40d94795806e3be2296c02d01de06f4064819b0a5a014a330c0e1007e081c330478f873a38f4818853107cd1e1622c839307991d861f98f608e9b03bc0f0819a8a3307c47a54277880a038425140b59d7a348c63240958196015200dc81f003602d445e889104ee0d3467d87430dee025443584c70ec1145e064874d005a301213bc517106a33ec3a186ab0bfa010c020803f05f2215c83590770482042c6818785030a082c72f82e104ee1f6a28bc0b30086010450b8301068102d605a8041007e145c0c3820b117a22442fe8cfb0e861d2437b87130a3233d47ff876195ae222228cc5190f2a13bc4448fff1141145e05880a3008200fc3c28229172902d600d80170216207c28b87610f0a04a445e8891016a02c428880410bfa41d467d88490e9230a43898cf51142) (ReplayFast.packedGroup 6 0x266036855d18fa00f405f80a9014a029c050809917b6038406e89e9190231bc63b845305820a6414288b71ce502662ae8c7d017e00bc1f7828700aa18cc31d80990d4e31dc5fac2c105320bb204cc0e719020264229845718fa1574643409981c631bc0738c81017e029432e86d3005e15140368bf518fa33e439d8011185a026416582cd18f6321c2aa855b18b631ac0ae84bd027a321418a8c6698b70ccc0aa8bf982022fe2616c0370eba1c5463581e103ca31b463d8333202d2fd60548bef9f72320a164c0e719022fbc05f80df17b6039c64080e318de0b2463980a7185a31f45fa826e985b038c63780df17b6039c64080bf0152029415384bd17ef14446424bf5804e02a41f34bef88a2114c5f6cc7f112231f2164c06d02ba078c16482791f161d74785831508aa115c63d8c8518ce321a5f2c15702ba05360a68c6a97c70b0414c8eff1d95141625e88a682cf07c40f681e718d631b463781670a0a2f6a5e7cc8117330fe46414b6f840e1442580cc791d1231c251bc3fd190527a601f80df017924de1a78933837606ca48cc06d05963a9a489c16918f124061648c7491fb11ac28848eda082238e229845518fa205464248e1808630a463888d7846a23367778028918731e4460c32718d522e607f814e916f079c0f181e1190a31ac63680ff190605bc76e48af8a2a32123ebcc83107e3d723d5cc8307d220fc0314505911a00f463b80d3050600bc02a86331d0a141463982c3045e20ec12e8c87062a11dc2388c8518fe41640f881ed0fae31aa282c88d18ee034c141802f00aa18ec35386330da6113c2828545115e321c23b8471190a31fc0378785097a31ac641816b1aaa22cc1998c6d18f607ac3d548af98ee0a0c06982c7100e0bb2282cefd18fe11c42828c86914f0554635489b9c6602a403048999c423f9a330c45f0cc2321244bc1f90e01223e0668054911b0fb4443cbdb110b017c641465785323cba325c32718f114161f684610e763bf41e9864b18fe141432b8c84910705bc707487787d20fac43b4699859a1a6243fc5ed0bca15142a4839f18f921f61908c7890ef389463e486380da444a423c1df03ce3e4c642472181c21c841f480608e430b44230855104fe1c842a884611d4a1a1c1e780130ad120fe0c18c789077034c168827d07da316a1aac44506a9208e0fd8c848cc311642298c7f190201d433045af8a9609fc341868d0e6216bc2c4882318fd16be2a582c30b5d20de1618e8f103708cc63a478d8a96206c3c64823813641b42a5827f058631d4341868d0e6216c42c284451195206e000800b1cf5205e03784511e2520560fd84730a212006219880118f607ac64f8c6c900311bc049809903be26341c08585069e120c63a8f910ddd195e64f8c6d03d607a463d8c6b05b60ccc32b464b801a0b1c0698453007a195432587310b6613dc1c98bc3178a16748194691858e034c229803d07d620043488b01051209fc1428bdb18f231cc6388e191d1231bc63d81e5102a40641c8800d072619543258c7f0e6214542198cc1190a16142ea481590021a44580828518e20a245ed8c791c3231bc13f8c731d1231ec0f280d3058e114c01e8ea51d4e203e0368c748d231a44144827f050a2f6c63c8c7318e238647448c6f070e31ea348c54907d60b1c2298691079e3c0c36d4691858e152422986910e431cb42da469180260b1c069880105da0a5c2a483eb0d0e1c8412f858318e614ec3488c71100f0a6463a48018a920b1c2298bed0d3d1fe60a987f598f21f7e0b88c828faf405c63647d59f0231e23e8ce8302da31e23e6cb2515fe0d9c56f47c995ba2c8c1b38afc8f8b238c48088ec8f83032475747bb962e254408d8a708f63162c47e47af86a20a523d5c2c50f291e9e0ae81408f47009c11e854307811e8623a8b1f0aba009c1f3479b80da3a8a3cbc0c11da51e3616882811e251e2e23a83e68f0f2e642bd89e88f073b1c241478188c61d723bfc01107991df63be828104f630b23becd61050e30c23bac36103fe0d6a3b9c8cd12d6045449b476f8ede2f9413f8be28edf0a041448ca88ed31e2c69e458b96de238449d45278b16149a362c4f509f224622c5c217041e244a293c8d70426230a211d0cd19de09fc5fb438d95a22bdc1b38b1885431694157420d8c1e2ba20eac7df1182083470e81d50afe108c15084cf108d0a862678837054220ec1db859d0719133e05680ab1d220e0c5ac4423918215fc1068423099e167443683b510f9133e70e88b88847075446084ef0846083430685f1116e43ec1208c991045108e4608575041a14ec21181d50ae61f041da87c5081e167429384ef003e02b42a2826f0c1a17c4057807500420dfc362858b0b520f9c66c438d946e2232150c3b5106d083646087df0af622ba0eac1d505420834039801d025a01c40ec434b8bfa24ca106c8c10ef20e343bc81d50216203c10681270f4e133c43b84f9118217c470e889b0c1616741a582411a3d0d2e3bc88c121f622641db834a85430754106810b11820a840938e61101e427443f41d583aa02ac0508ae1044d133e46083b90766225c2bc8862854302ac050822683ab0a8446081d5071b225c2bd87cc83ab0a8470e889b00e201cc0ea87a709f22304038807303aa1e9c6498c8b0b0e182c1c6888e869715cc43142a18542)) (q (ReplayFast.packedGroup 6 0x321c0a0823518e200bc02886330cba0dcc0ef81ff059240ac09f413997b6057406483d103be0e7409c86d70002000c24646d782ba0f4409c80c903be1b5c028800920cd1b5e026803707a2077c06481391dda39c463682d303fe31ea1e8c0a50dae31ac3c087d107a11e0605281570f021e9e7418bda8f031b5c63580b718f209cc1938c248daf02dc36b83150d462f6c1e8804d02ba013c6438c6f04e607d40fd823520c240ac6428b1f0a8a31f428c84bd08be199c36e83d28daf029405b826d046a1b5c0ab8e8304e62f6a36bc0a50b6a0f42351c0a50b6b330463c45a9869231e2246cca115190f465ed81df016e16a41438c8518e231e46129061064e0c8418e8315065231ac63d837318de07d4636902b1d0e341c63a865f0cca0d4433586c3197e06748518c7f09a212346434141816e09bc58f8c7d04da0c542a281df19060f447ae8bdb07de16a4642845f0c9631ac25e82a91c6205022d4c205040e07ec635837318dd0f4605b826d029231ac1e884bd190a081c0fd8c6f107e0dca1e8c0b704da0524635831504de15140ef81410cce38bc36e8639107e2f6c1f78057000e0f421d1ce1317b509ce1438c70809b31e4641839d02ae02dc1398c73009a31ac0a8c32702a10e76230845708ba31f46408c7f07f23892139c54b05020b440ef827318d607dc63780c90f1a0fa41f783f118fa0f7c640427385a2057463781fb03f2321463d831704c61a343988a9e809b057463781fb190a118c63c8c83007209cc066804d19020e741d1872d1d4a0aa402589cf07f231f2154c4bd07a509ce0fc8c7b05a607ec642846303ea31b403581df016e027c32a86c10e6216d42a28273062a0aa463a43a383f231ec16981fb190a118c2da839d817202dc2a2887f19f904e62d48315014a02dc1368273046a31d4638806d059a0e743c0813917b50e760528c7919820dce5ed80c918f602dc05880ab06e6321c1ce83a3050e31c463c8235184a3aac44c8329063a0c542a2855518fa17bc1f786d7190a080463683430cce38bc36e8639119a014c25380070e760f3c6408459205d0e8e1ce8373190e2f6c0648c7b03be02e405b80370d460c5472c8c71005e213c13680510a8a156c2ae822d18ea18cc31b8e6718fa0b2c48c868f193a117c63f8c85074608042c287af18d91a8e5ed80c903be02e43518c71005e3bb40288c6d0c66080432e8c850f4e12f43eecbef18f91a8e1b98c8717b6032463d889918fa0fbc36b8059190a18cc100865d068631b21cecbdb019231ec0ef80b718ee0b141c3828905d60c547a28e9a85d72f6c63d8387058a03246128c71100e0baa1b9cbdb019231ec0ef80b719420e7463b828906e61d6c18a86a3184a18dc6148c70873b2f6c064839d18da08046428ca118f602dc05880ab0fba0a1c6388c79046a309436b8eab06520c7463e85570bde041c46647dd990a118c66d83151cb21f723aec80f0eb9336e63d8c8508c603240ef8e9b0e162a7c2a28eab0fbb1f743ae8c7086e703241c382891db60dca44cc0b70aba418236bc0c903be0fbc25e845f0dae0a9c16982c51902321c2e58c76873b32840ef8bdb00d60e7463e854908c20fbc3108cdb050e08d4638439d841604c40c8820900d6328405c85a917b60e74013823d046a31c41f382870abe1d74733845d113231fa1cecca117b6336c22b845d190231fc1ce80b907e638ca66dc0f500d6077c05b864e99430b3463a4907862a09b22d7c04503aa02f416d82d718ea31cc63b806d0466328406585af218123f6168844f0b691e060fc820718de1e04642413980c204e41fb8c7c827301841f48e8318ea321c166806d04d208d416d8023003e1514230813907a623f43cd8c6a91fb1b647178157110a31bc0f18907027e033c068902b18ee32040ff84891e1904e6011879b18d604e425e8207190922662c983a2827331c46358c83097a3214116801f003202f4234846f190231fc09c8bdb107e3a0a09cc393007a00bc77e86270daa04e430e42c998ea08d4638801f00320b242ae8099113231f2164cc75046a31c4013801f00321e2c63e84bd190a11dc710820705923cb447e80e899a715743c54869859a321c1608c7701320b223cdc20302a909860ea826118e9004616282d30021098616082cd002331dc64380e708d63c32006c315007a114c06680110c6618dc742800d18d605c4639832118f6334c63a417187de0a042a68260801b011c00886330da6003423d83ef078a0c9c0b88c73080e0a04434401187da03340ab8d1900b2344c63b828118e231cc11a8e59064e1e6c635400d82ae114c5ed80cd0a8a0fb401e873b1dfa0f4c0068007002231fc02986330c7a197433486f30fbe31ac25e8cd5190a04ec2378715090610cc62b84d109c214446368207033a0dbc63d4cd582ae04f464181e3030231ba3cdc0cd03aa010c0ab8453062a0c84194831d18f607bc46680eb0f3631d2669c1ef1231333644280df1d0601846cb80df19833a0c0c18c8282a309b401181509953223c1438c7118f20c9c72c44a980860cc42f78eef020637d42544ca183aa15342a58c7d1e7e321a64cc54518ea0b5463b82dd190e00e415f8f0320c5324e1a8819c991f07bc01c8317191a3a9c7568687001e0992646c00900164352645c2650cc64282616c1e303ca22de635833318f5) (q (ReplayFast.packedGroup 6 0x1ac08181010132027c242845308a231f463f83a11121121601281010206084407f8c6d03d601ac04c864b18e600ec129809f003a005c026844f017a121464286a51902410477980e118de31dc7998bda890b115422f8c7d07422f3c85a4253802e007402680bf012e02f42358c80842303fc63681eb01d6005c00e804d190e094c05f8097017a3204233846908ca31f46428c7f09a6320c10886e30eb231d2108c097190211a4642846518fe134c337819b0376084462f8c6e84a7321c12980ff18da01ac04c81eb0c9631cc01d879d1d7e1c2c73c883f190a152c3258c730132013442b858518ea2ff418a848502a520fe3ce80251ed231f463c883f0fbe289241fc64b18e6154401d80ff18da01ac04c81eb1d7e39e418a8bfd18e91e76230845d17d9094e643864b18e600ec07f804d0a8a094c3028153090a1e74227846317ed1e762c28545190e31b40f5806b01321e7234ac70b0b6d199e0268510890b03fc63681eb0c9631cc01d809918ea08cc1a8866705220a5463c82970b1205b463f8bdb090a218c13c8c0318e1094e2a28c8701fe31b40f583650c9631cc01d81030202026401185ef0a6214a463a836304660d443338291052a0a5c2c48c7f090a218c1298c71048e2bf2242c025002e0074026844f08ae11842158c8118fa12147ad466780d6026407586951d2619bc326819d08c211742688c7d1c7a31fa325c64b0ccd157e2ab855f0bdd208e026815702a5201e640904101ce03846378c7717b605741f78d188f57008c1374767804a334a333c02304d902663b382bf004609b43b38099190e0b4c09f42cb8f56050a04cc767057e03ac011809908d611d423b8471190231f46428c7f059609d418a83850cce31ac25e85190f5738c43c2466780461d9c15f82cb04ea0ccc3338c7a870b0fb43d58bda8597026423a8c7d08e231fc1c98477190a11ac6408767013a03ac0128017003a15141f583cf0daa19ac165834f161632fc26c810718d90b2e04c854508e231fc23b8c8508ea31f43b382bf01d6013463a82cb18f60e1464483150f5f331463540998ece0afc00b801d0046013405e8c75059631ec137809916011e3613784d98aaa13623c0c51319091d9e4808c728eaf07c40f681e718d631b463780ff009a244c0a747318a960b44140825f0d1a1cc447e46ed8b1231d200cc023009a229c22b80970a8a009c01c801918ea01b41668ebf0e2a1c2c37685b10b0a162463f846d085610cc43b84828033007c00c81f103c607bc6428c6f18f611cc657472f85a212f42a88c8a8daf115c230845d190231f463f80750e8d1a8e0ae81e301d6000c81589331e71199e1658c748b6b07bc31b8039012e1a8a004c1ef0072025c0ae86390cce18cc31b865d027a00242da8c870f4231f422986a3923231d2333c09707e2014a31cc1ef0072025c0008007000600bc09e8c710cce3a5c75586dd0a8a1cec63e855d190e16d622b82d31d4d025613e80948747055c11442b785be0a66026838282a30b6475c414182d63aa209cc06d053239ca058ce7917f9013602685b518f9025e06680d1056d01360268c81012e31ac0fb8c6f040a22ba04bc04d1902114c0588c7303be320c04b8c6f01a204e425e8c85040e080463d8c6d20560b3c18b806b151a055c0ae8bdb0806228209cc04d1902025c637813918f6081c4574139809a320404b8c6f08a603440588c73059e15346474097809a320422980b118e622140fa81fb03f22f6c6368c8518f6033425e8756809b0e8c0588c730502025c0648c6f03ee07d40fc8c6b18da31ec18b804d02721cbc3328e2f000a39e431c81410a8a348a026c097019631dc02685cb190d025e04b80b118e60a040ef85b518fa15341f78889059e31ec35181511cfa0162351c1f9040631bc0ae8c6a8b6b02e45f7437385020b443c64097816231cc140809706e60f46642845f07a231f21b9c0b118e6077c102820703f631ac1b98c7a891b0e7464143d188b631fc5cc8e2486e7303463742c9819e032c15bc88718dd05460ef820303fe081c635902b0ece32120a0c05100ae03341f78c810a1a31f209cc1f703ea31ac7438c6c816302c43518bda816304e405b80b102ae054463c40b1816204e40fb8c6f019200dc1028c85040631ec1e881df016e014431d86370d4e0504136823518ea31c4600891918ee118c22a8c87053f172c64041418c9604e2058c139016e02c4055802f18e208d4137826d0c0a0cc40a588cc82731a8c09c413f90fa31ea09cc141190e31ac5ed804d027204fa0a0cc6b07a2029405b82b704da050458f831518fa3a345ed815d18de07d40fd81f918da40ac6428c7b053e146215bc0a50b6a2f6c1648c6f056e208a164cc6b027304e464142b7846a31c40178c7500da08ec1e881df18de07d40fc8c6d06c631ec1a882cb056e172c64083f1019a11543ca42b798ea31c463b82b70532264214fc65f0cce3a4c36e829f045a08d46388c7505220a5c14c8e4b18ed0a7e1378b1f0a8a31f422f83ef055104fe63781f918f607ec64281f518da0f4405b813f04de09b40a08545062a321c74386650e162a7a09fcc6f03f231ec0fa8c6d07a202e405b80b101562f0c5e2823b046a31c463a836306a223545418911136e13e40e5867b0cf2185c366829f13223a8415b413997b60f44064815d0272) (ReplayFast.packedGroup 6 0x31f401d8017003a008c026844f08c2117c6438c8505ba09d405e83050212129c71b42eb80460bac16d848590fa09b21bacc7506c700ec635806b03d203ac04c8a8d02ae00e4326866b1ef20d440dd8a63044a31ba175c191042231f401d8c6b002e0074026836305ba094c1ba844f08a602f46409041100e039c0708c6f0c6631dc5ed865d0686057418a82ea86eb00ec108819106c60b74129855518d607a40358c7d007202640758025002e0074011804d013e38bc1ba8519190a11dc28984a71aea09b21b1c6ad1d3e15842f48108842312145ed85690a8a141c01d8c6b0132009400b801d042231cc18b8c7b06c6024c0f881e3026632146378473195e31d463b823304fa097c74286330c950d8e01d8c6b0a0e0844639831718f612145ed83630ad2151418a8099009a0e0c177c2d718ee31d4164827d10c508462428bdb06c6141c18a803b18d600e40118ec104da31dc63a82db05920a2463d81ef0422418c1b386a705dd121651b802511350d8e2838315007631ac1b18c8108ae11546438c85090a31cc331c31718ce31ea1b1c025089e0d8a2dbc03b18d6005c00e804d1ee6039c63d8f0d062e31ca2d7c15d18dd15a6012855f891a0f8a283c0251906141c1fa83e28a0f141c2398c85007631ac22781f108ce320404b80eb013211b463f806f19062a340ab83db0999141e0128e33091b0fd4641448588ae1d9c643445d84fa0254002825c88a315742e74363973238ca14ac66317f90846036803b18d60264075801d004601340f7821118ee0a5463982d506c63c344f480e317b631bc0ae8431151a1b5c643855d04dd10c616a83758046241a1b1c21118ee0a5463982d5007631ac0f7806d00720264011844f08e611b423a809f1d7e321463f8c870d821c2c2c490a3062a16dc2a28274852b00ec63581ef00da00e404c831706c6113c2398475013e321464386c12145084601d8c6b03de01b401c8099004a0844636837518fe10c4639831708ba0a5435f8ea706e2114422d8c6f1902321463181a71c211176227847308ea418c642845d190d10c61088c6d020e041401d8c6b03de00e4011855f086202ec227847308ea09d48318c85190e0c5422ec6c3214510c61088c6d020a041c2af87f886eb08446368107020a009423683750e4231ca1bac46d06c700ec63581ef0132009418b82950d7e0dd214ac6871e862ff2108c0eb007631ac0f78211033a026403684d106c60a5463983170a0e321401283e70a8a2ff434488150d820dc4637436388e611b464284d318fd0a5604c803b18d607bc01c829520c61c2c0128363190e1fe42a28557206231fc2c485b087430c541384295804a113c14a83638aba0f9a14ac44f190e11743c78c7e842300ec63581ef00da00e404c866f013e012c1088c72852312346434211889e00941f3855d190e115c5e78e32809719c436186970cda1a1c1198317052209741728f3c807700940258c8706c61a9463c87df0422012c64382dd18e600ec63a80a705b231dc14a8e75062a01340a9429584fa1f445ed403b8422012c64382dd18e600ec07f8c6d05be31ec63a835104660b6463b82c90b5e02ec035809901d6009434286871d2619ac7538295033a11642c2843086c708440258c8705ba31cc63a823305b231dc16482df18f602ec07f8c6d0206040404c8545074231f413f883f0d16097a025c211090a31dc16a8c7518e61d84342804b0a8a1a0c3ea828117b5012e3b086850422121463b82d518e600ec07f8c6d05ae31ec63a8351046604041b185af00d602643ce864d104631f42a885690faa31e45ed80c9009631bc0b488e49047084405d87f9804a0f9a3b0c0ff18da08442428c7705ae31ec63a835105aa31cc11985af0176026407580251d2619ac14a819d0b0a1624218c4d1086231fa390c55f07cd12162428c730e422f6c1448c7901fe31b410882db18f631d41a8810106c60c9c41187df11a91c8610880a70fa1121613f85af0132121464284630a960b244318c748ccf1a443908c808c9701641f48e32890b121422b846119021d8463e448580760b242d7821101fe31b403580991d7e1a9c73c848518f6192c5ed88850eb631ba325c5af01fe31b40358099042202ec012804d0c9631f42a88e8b062a1fe2325c3e71c6615141f48f12890b02ec0538c7504661f442b48bdb090a31f22d7c2110176029c07f8c6d002e0074026809b03da07840f58c8518de31ec7108885195e0b6c6438bdb18ee31cc13e848518fa20ec64081411905121602685ae8423084463d804d07060c8c63c421181fe31b40758211090a19bc325847708e2213c642464b890a19bc108825301fe31b43258c730206040400e86670a8a0e8463e86e318ea20fe0f5809901d60094119835110c61a0c0ce84590d0a134463f8e930862161414a46e3809a09fc1408c7713d22f6a333c4850cde084412980ff18da07ac3258c7301d60094333883f10ae31fc3718e2318ea13446494857804a084441f878b18fa094c07f8c6d00d602640f5864b18e600ec33386550dca0e4c2e2804d0b0a3e5420a483f8422094c07f8c6d0c9631cc01281030cce121433780eb190a20fc427cc7f197e0d4463a483f98da1b8c27384308dc700ec2c28a1d18e9199e3338c8508be1a963c58c7c890b084412980ff18da07ac3258c730076)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31cc2a8819d190a02c4129813b007631ac04c8017003a09fc02781e318de22147d68bdb10763202058c13b027e31cc1088c7d007631ac04c8233016209946438551191e31ec16b8c7718ea09fc348868319021a3436e905f205d02c605d813b027e31cc0ce8c85042231f401d8c6b01d6024c04b82c9190231dc2db82d90286321c63a86650aa202c2132c13b027e31cc01d8c6b013203ac16f8c7b18ea07bc18b8f18846704ec09f8c73033a32140258c6d007631ac04c80eb09c231fc037823304ca321c16f8c7b03de3c1a132c04b18da067464284e118fe134409d813f18e6084463e85510dda3c52119c0bb02760674642803b18d603ac04980970592320463b85b705b2050c6438c750cbe1b8414a413b827e31cc0ce8c85042231f4026813b012e0b241298c8118ee02ec2db82d90a16321c63a855117fa43a414a413b842231f401d8c6b027e31cc0ce8c85009631b40758017003a08cc0f1813b18de22141d08bdb070a321c63f8551072609947d68c8110761cec63b86d9209e38bc5598cd518f1099605d8f2c846704fc639821118fa0bac63d826505ae0b7c63b8c75190e01b4119855104fe4302132c265062a0bac14c8c7a84cb084463e813f18e606741328c8485d7084463e803b18d604fc639819d190a0c5c132c2eb04ca321c40784770a9a026409f8c73003a1b8c745426585d604fc639819d190a012c636821118fa00ec6358039013203ac00b855106ea3a9c5468e8b1d4a1a1c0ab827f04ca31dc0098f29079e32041f68e3f17b50dd60ce8c85009631b400b801d009a01bc63f846f09c238dc05e42eb833a32140258c6d009a02ec175806f21de31fa175c2eb18ee029c09f8c73007631ac01c809901d63a9c546868702ae31d473a827d0f4d0bae09f8c73042231f401d8c6b0072026416c8c8718ea15440368e7717f904fe0ce8c85027e31d416e8c8700da026416a8c77059200ec635803905b631ec0f786550dca0a5405d804d0a150a560258c6d042231f426884e10eb231fa09fc19d190a013409f82ef190d04fe1758295042231f401d8c6b01d6008c1ea8bdb07da1eac2a283d30db238bc1368315212a04fa175c295033a32140258c6d042231f401d8c6b0132008c1ba81350862321c1ea8bdb02ba31bc1c28c7f05d6189a218c04b18da041c08280230f190dd614a819d190a094c0258c6d020e041401d8c6b013203ac011837517b6221463781e307aa321c26c880f04ea0c5454643d5842231f401d8ccd0d2231da1bac03b18d606746428253013203ac01183750c9e07bc63d802309090e8623b8f2c870b11bc6f04375833a32140258c6d009a01bc3d68c7e852b06746428253009631b401d8c6b013203ac00b801d004601346408fad08d231bc05e81e301c22f6c0ae850b09c231fc037864e84a7005c00e804d017e025c05e8469190106761298c7300460a540ce82c918ee0b541d082eb8a8a09ba14ac25318e610c463b82c9062a00ec63581f1004609c464c826c84a700ec6358253062e0dd463d425385d631dc1088c7d04a6321c2a88295007631ac0f884bd013203ac1d08c8d1d590dd61758c77042231f41298c870aa20a540269110852b084463e803b18d603ac16b8c7518f60c5c14a8518856f055c3804253901e0bac63b82d904a600ec63581f1042231f425e809901d63ab418a8317056e31ea1b1c1571eba320a175c2c9033b203c01d8c6b013207c463c821118fa12f40758e951ab23ab2027cfbf10d60f52025c04b009e321c1758c73007631ac0f4806b042231f404c80eb002e007402682d904a6067405e89e901c6039c5ed8c6f1902057422988d9151a321418a8662833b013c643803b18d607a4035821118fa00e404c844f08e211dc235865518fe321464086dd072612f41c283cc809700ec63582eb18e6067418b8c7b062a31dc0258298833b31dc02582eb18e6084463e803b18d6005c00e804d033a31ec1b1844f08a6198405e904117b61cf4637436398ee0b240278c87007631ac0f4806b042231f404c80eb009a3ab425e8c8505df11dc288419d80960b241758c7306ea084463e803b18d6005c00e804d089e114c05e8c8101c241045ed876518dd012e164804f190e0bac639803b18d607a41088c7d013203ac02680bb05be31ec63a831706a2012c1b1819d08be13443c0404f85d631cc01d8c6b03d2084463e80990aa21184283851318ee0b24333804f17b60c5c1778c7a8a27141c05d821118fa0bac639803b18d607a4075804d05ae31d463d823306a20c5c3978755190a1a143358f950339141e1088c7d05d631cc2a8803b18d603ac00b801d009a141c28980bf012e0e8405e8c81062e11a42328c7b190a31fc77f874e8a2700ec63582eb18e6013c18b8c7b0a0e0a62027c21118fa118401d8c6b03d2026403580390caa1b7475f8e7905d631cc2a880eb151a3a2c132827f002631dc1e783e9009e38545ed4507842231f423082eb18e6154401d8c6b03d201ac01c809901d6005c00e804d062a0e8475f86551d5a3a2c73c86dd097a09fc1328c8518ee004c77983cf07d632021d0c21118fa00ec63580eb002e007402680bf012e02f4640846908ca32146628c7e85d7008c17583a10592189463b43a183220bac28380230a260b6c16a8c7518f631dc1d083628a270bac3d545078422) (ReplayFast.packedGroup 6 0xfb4602403b81660b740068f31016600343eb8bdb015a0a2415f82dd190e31d416d8c7b01be0fa416487d717b6013409c813f0c661a7c02c875b02ae00ea09fc6df0b6504e616e8c8708c20fcc63e40ad816631d416e8c87001a0b243eb8bdb051202b463886a101bf16142c4835518fd02b60218013046a3e7411a800d0fae2f6c14480b318ea0b7464380ad0086004c63f858900520e541cd8c7d0b320fbc4e540b3808601340598c811d3231fc09c80df18f904e60598c8100860134233813881bf02cc6408043009a037c64284690273075405e40df81663204021800d0fae2f6c02681d5017a11ac6438549058e1d5c72840b38086003417087d717b601340ea828907e202f4059826518fa1a44643813908ee11c413a8c8518fe0c5412988c3097a0b2c3c280030dba18f402040b3801a11ec17080b308a231f2059c5450fae2f6c1f8800d059201343488c8708ee11c46428c7f1dfa1b7431e85151a320e8c63740998b121a62006c00d18ed025e72c82ba80af0024637404187da223a00cc279045e00bc447824d0d0218ea006c7d717b6004c02681d5001a151419c801918e60544755817118e200bc1198c7d0a920fbc643805508e211dc3198c7f190a1b4c3c28c79097a23042824019801a0754026854b0a9a321c63e82d916cd00363eb8bdb0032010c63982810fa61f5c5ed8019008631cc1408057001a010463587d717b60134175876a801b18140228043182a01041a0856518fa1f5c5ed800d053d015e00c805701660a6202bc7d717b6010c6398281008a31f4020813f18d6004c0268c7b183e0b3c0f783271e16114c0ab8be5190200ee7548c6e803307543eb8bdb00260064140828718e631c463c8e59046a0ca418e88cc803300ec64381d50fae01341b8801918e615941b180bd18ea037c16b806d0d0631ec3438c83185e0e746828c8480330dc401d8c8703aa1f5c5ed804d1e1a113c00c8c7d1d3e025c640846508d2098463f8c8500ae3964638813f0551015e3eb8bdb0726026436e863d00de0fbc0ea804d0c0a094c14a862100ae03240ab870118dd025e0ea8013012e0aa46388e59046a1814466401985aa0754009804d0e8e0f746408e2d04d200621b8c1d50fae2f6c1b88c7302a23aac6388171055208cc63e43759cce09ba154c7d717b60fbc017844f0026013464e805518fe18cc23786d3190a0f4c15488c30a090dc601d8c8703aa1f5c5ed804d05a20d8c05e80df06e231f4230832686e3320c1ca83f507c10d8e3eb8bdb10361cc2193c3ef0c3505c63eb813f17b500ee0ea87d717b6013401d82d9190202f404b844f08ea11c423b8c7d18fe321477e806f0db63a9473c8327067232740178c711d5605c463943398fae2f6c140828718e63aac6384327809a075401d8c810fae2f6c2388c7f08ea31f477e86dd0c7a1b6c73c8ea500de11dc642844f07e2025c16c817118e6156c14a8ca900a631ac0ab82eb8e0216ba14ac7d717b6004c001802f18e2396411a88cd062a0cc43d741718fae2f6c0268d0502e2444463d4167858e3a9a09cc2e1190e11dc642803d012e113c11a8c7118ea0b0409c80bb009a094c0b3426598ee0b2423a846d190e31fc137823518e231d4142903e84a707c40f988b684670e542af421188e63d220a8c04d02a23c320cec19d185a0c5463b82c90026013443e8c7b070e08cc1088c79064e0ca418e8c6b11c21a8c833423398f631d40398c6d217a0d443de4211833a30b418a82c900260d3c18083710d7e1b0c31b8e9b11c20ce4635419d82ba230a0a8cc2301c631bc0738c81001331e418a8327064231ac0048c7a8287053c635413f819231bc09f8c83030231e209fc04d019231bc05f822881bf2f6c1648c77012e320405f80bb05b20b546438c7318ea152c14086830d1a1b7406f8c7d01320e4c63f8445190604ee1ff849281bf2f6c0648c6f01be244c009804d029d037e0648c6f012e32040268c6b01be055c75440df859231dc16a8c7305ae31ec18b828105b2321c2a58c750d063a1431986891c5e025c6408093027a000c02b83e907bd02c616a848481330fbc80c404f83ce4162025c01707a100ee0738150802f013422785108027084463e804b18da004c22f8459190a327c63f4013809631b401d8c6b013203ac00b801d009a0674642813b0162013c643880f08ee02f40098c8120823ca40708c6f18ee2f6c0ae8c508027004c06f8c6e8027050c058804f190e203c0ce8c8504a604ec09f8c73042231f401d8c6b0072026400b801d110a20a44468bdb18ee3d4400986db0dba39e431e845d02660162009c21118fa04fc639888d003a005c0278c87033a32144148c77028622145ed87f70a8a00ec6358099007204ec0588253101e3d4423b804b18da00943c283cd18fe004c27088010851050e0278c87027e31cc0ce8c85002e007406f8c6f110a20a45ed827d18ed037e058880f033a3214129813b042231f401d8c6b013203ac0f182a71d2a0d8c5ed404f833a321405882530276012c636821118fa00ec635809901d6005c00e804d009e31dc7948c81028631bc0f182a717b627a406f846f1d0631fc0ab806f1d29050e058819d190a005c0258c6d009e31dc7948c81027604fc6398099042231f42a8801d209e22342378cb318fe1b6c38586ed0b61013e1088c7d027e)) (q (ReplayFast.packedGroup 6 0x46c46e413791f20444547413586ce2c1a099ce35122e3f6a06fc98d06b502ce4e7857b167d02c642d82251aa502b62cb82bb08e242ba051c3a5085d02862fb8df0813b16f47b7409b80ea11bc82640958bca17b419f40579f9e164a02ac8b3067d010e02188d6809b340c6a9404b8b4a01e427f905280930c040204045981e1caa020cfe910e215645f9403b864a0e0a00bc0290a72004e2108596802317ac2f1833c801b0b7c828400b82ae04bc12b4009819e059a002c455018e10dc269819b0ce619bc37286450822001c03e40038892023a000c001062a16a2000c0010006002c6398001026e31ac006800518f631d44348c71046a02c2002c00d01ce32040058c73001204dc63587d717b60014637815d0002027405f86390b6a0142005c9010001002600680a9014e028400486e318e500260028c6f0002003405087d717b601340058c7b058a004463b8c81001200ea002c001001a038c001cc77058231d2000c00d000223b400087d70006003402580e88007000c000809b026e31ac00680bf0152029c05087d717b6013407380e30dae32046378c8708aa00140ae8c8518e6319c63d86e31e15000e000809b026e31ac00680bf0152029c05087d717b60c540018c730026038c637815d0dc639fa009c001062a000c639801308f600343eb88e301d1004e09b8c6b001a1f5c5ed8c812082039c637873d18ed000e00687d717b6000c6388005190241040738c6f18ee0a0c0ce400581be31f422a8457190a321c2ae82108007003405380df18fa08d4137855d05210006000800518e6000c005c87d0fae2f6c73782728007001463980010006055c63c8321068d000e00180570c761a9c000800518e6203c0058c77002e0cb419a801318e231d400680bf17e9004e00680a30142004c46b4017801a000c02b86330d1e00040028c73101e002c63b80a7009a31d4580823117c5000e0028c73101e04dc635800d017e1f5c5ed80371ce2000c0178a8d18e20c5402a4005802e01140248633000a1a343438e790dba203c3eb8bdb001a04dc635815d18de410464180bf006e3a9c84f8135190a30bc63e83ed1e9e0102002c017001a04dc63587d717b601140ae8c6f2082012431980051aba31e2002c7d717b6003405180a1002608b4002802900820e5463e40498fae2f6c0228017001a02fc01b8e85101e1c5409980ac808b011463b8017000204dc635800d0fae2f6c407804903e2078c6428c6f2082015c3198e85012a31f441d8c8718ce0c54056ce7518e9025600680170152028c0508013072a00a4116814304bd015e006813718d6078c637904103e2321405f87d717b601644468c7d185e320a024c04518ee005c09b8c6b001a02fc05487d717b600dc38a8ea71ce22c3c3198687000a016412f83e9079615141f28c7c808b005c407800b826e31ac00680e318de078c0738c81017e02a43eb8bdb006e1c54319800b00b1005e00680a9014e0284371400b87da1f72000c13718d6003405f87d717b631ec0f7801718ee038c637815d0002002c6394001826e31ac3eb8bdb001a005c63b80e318de000472c8c710eba00ee3eb8bdb1cb209ca00bc0010fae2f6c01d828304fa005c638823518e500ee00680bf0fae2f6c01b813718d631ec0f7880f1d4e1a1c74b87150cfa18cc054804518e60c5c7858e8b08ba00ec2a2804900823d2463e404580021f5c5ed8045005e31c402ac235001a029c1364045800204dc6358c7b03de1f5c5ed8037001a02fc40787150c66029c009804d1ce22f946379041184a01146384017801a029c3eb8bdb04fa09b4639400198f60004639880f002d01163eb8bdb0506003405f83f100a9005e18a813718d607bc00680bf0fae2f6c01b87151d4e19f474b8017007704dc63581ef001a02fc3eb8bdb006e004c0268c812082039c6378c7706860e1c5318c6d126e1f0200bc13718d607bc3eb8bdb001a02fc05180a10026005c63b8c79063a0ca446b8c71005e0a0c1f88794802f00343eb8bdb01c6015a000c13718d631ec0f7800d017e1f5c5ed800100170a047854001862a04dc6358c7b03de003405f80a90fae2f6c641815d18de41040718c7704fa3ee463e83ed016600040058f89012900360568c7d002e003423987571909003600b804d029a31ac0f18c6f074602b463e87d717b6003401d8c7304fa31d416182c9008a18cc31d8e850d4e1a0c17686570a8a0a5c638875107cd05360568c7d001a00ec63982c30fae2f6c13e8013009a05540a7831502ae01143198e8504c6050e2a28f48808b02b463e87d717b6003401d8c7304fa0b2402c83e91ea9005e0568c7d072a02b463e80451c66011400b80ad18fa1f5c5ed800d007631cc13e82c908da31fc03783e30a8a20da022c0ad091a31f200bcc83015a31f4022804d073a321c00b8c8508aa116c6408c7f07f23a642e0900c826f004c02687f5029d04ce18a8013009a055c099814c826b055c009804d026a050a056c0ad190204dc6418013009a211c637813918d607c4642813f88d23cb209cc16b029d04de006803b18e60b0c3eb8bdb04fa0b2409b8545064e037e22f80de826f003401d8c730fae2f6c13e854d07de22d43fb875f01bf005c64240b3806e1c5475387951ea218cc343800500b204dc12e40ad807631cc3eb8bdb001a09f416184530592) (ReplayFast.packedGroup 6 0xf3454c458d8b1a434a3cac5a504c513162f485628263181424a85e90bda071c1a283c5026213123c7c269038d192e0d3864a824b0494014478d89ee13d45a547818c162ed23b9c4f509f225522e9c6b50ba51dbe5a482fd85fa04d4561895b1b6a2c1a17ec13515861dbc5748b071bee36b43a1820b042e1ae447882fd024e355a3b7cac3026a17fc1068ae9167e2cd45838df71b5a13d43a1820b0eee1ae44ae85a105fa28bc59781910b8702240ec41358ede2ad43b7813515c911b62e190b308da3e923b7cae906ce2b0a3b5cdb706891d9e2ba8b3a8a7f148c29f412981fa04a23b2cd0f189a370c6df8cf31b7600b45514761814e385a3afc3931a191d762fb8e068a37140c28d433183fe2daa00dc01b0661154600d85508653006c194430b80360c2a363c01b0d8d123600d848c8c37006c30d448580361212313c01b0c4d15a600d8568853f006c14f400d803600320f7c01b03dd054600d81508137006c04d41438036050a357c01b0d5d027600d809c8eb7006c74c4759803623323abc01b1ca51d5600d8d748ea3006c71d474f80363f723a6c01b10b91d1e00d88288e7b006c451473180362a0a0dcc01b03711cbe00d87be8e57006c58547218036398a388c01b1f391c2e00d90888e03006c65746f580363c42377c01b1f751bb600d8fac8dcb006c71040bd803602f2014c01b00511b8e00d8df48dbf006c6fc46bf8d6e164a310c11b0169184e2bd856d1391083600d860d0c1608344368b39168e1b7c7b3842716160d6c106860d1672184c0d4895b160e0d9435f8b488c27006c106860b168e183459c886d0c26127c27584270c411b0629580128c272cd436f8613166e02145a488090d82256a36fc60b168e2cfc6838b450ada2d2236dc01b1fea06c421081ee8daf20742cb422b845621c2361c5ed10e11b0608d8a7a8d7f184c3088e550d9e0e721dec01b0652207c014401780360ef47fa81b1002d1ade00d8f348d5b397428f46a78c1a3822352c08905751a8e13486f48d432fe40a7469f8ed2070c3b7469188b21fda347c60d1435024e04980528c5f18bc27e8e428d1b12dc095468b86c20d7c2f58301040e3b942c946898d121a2c5d7857d16851a2e2bb857116791a264e689f30ade27e22b3c5eb0bce17b42b38b311d3d0c3e1cd830f0bb6177c5bc46878a5e08d42a14685886e1cd2340c681038206fc6744681800206f4651403f846a00fc70a8251114a0ae2198c3310aa212a233ec4dd08de2dea339c5fd1f4d19c6036806900de32c22aecb9d177e1c1c5d445518bde0ca625384a500510c2e2f4855c85bb0c2c377403f807e38fc79d82b91d6900fe7098235007e18947e785ce807f15440ea8403046a00fc16e8f2307560ed484487bf0ce22f74090867305da0ca2339c12104d61814339833f1c32075a339ce89031207e47c14671846a0b741fb867104a2172415c4671846a2fa412a42dd846a09b416e8e590ce11996036806f1b4d15460ea8e13046a00fc3328255028e4222194c23504aa06242a0855121120ca408385ee8ce3384c2e7466f872e0ed4333d0930855199672c826d05ba173a331c60f1605198605480a50a21195e1fa900c8cab14e42c946538bee13f408d8d1e8c9f06c4325c4a7021118ee14083f1102d130e281849b1d9e21342618191041604c41044639822e3f62123cd45134a091c1248a148c4f0df4310cb0b06c1186e3df87d88c0717a42c84051805a03240af80508bc301b41608ea68b6f25e427c8fec8b6b179c2f585628b6718a422645b19bb229442cf8bb28b5f084c0c983670d6e156a12fc0dd00c1033e16080cf04bd16a64ab85751229162e70d81868223162c3d8897102222a4a2ccc55f062515a614e90888abf29a44a4811b15ed044e2af8d5b02260444548455f91f6233c08d88de8abb0424357455b86ce0bf22a8c305211114b64b28cff16a5146649a821314dd094e1a682528a27231c10b894a8a0f04043cd45059bd237ac6638c69086e1e5a250c60315c512360918028890b051c4bb400d81ca00320b3c1e102cd11d620e8a76855b167c156445d89e6333a228c1fb045110c6011885e870f17a41c343f989fa3f521f0c4f91f890d1e1fc834685930fc4164414183ee050209cc1f702710f7e0608abc87bb00ac67542d785ae29b21eac1bd0e990f4e06d8d8687a300fc36343cd8bea3baa1e4c5f50bc10e961828c0a874717dc46d43a18b422d3a1cec5f115410e6e2fa8f76870f12946f943758b4630aa1b8c3030f6501fe2c2807e86c715e44f7434788ce3b8a19cce2507be1132193c0d701190c5e1f98f5685db035c1e442eb83d233d203dc29b00f50b2e1cb844907790b260178287111d0ac62708e228553179460341f383e6194a153c4890b7e0f6c832429f824a1aba14cc21105790a561db808485231c4467d428380b6020c074427d9e92101a13cc269047d09d61aa8fd8801b11ac006423384660d6a139c11b1991099658c811b12a5098e03c84ff1bfe0ac2130c3b50109097e0368e8084bb300c0964253867e0d0416d8374849b0df46e0415d9a7e342c0ae8c3084670b6c13a4231802617a47fa40118022158a108c2b904b107be79a8596833b13dc250417188a60a9a0b3c15f0a59054618283032111053676c83be8287008c0138e63077d04de3b981370226))) (q (q (ReplayFast.packedGroup 6 0x111c2608a931a760f32104c01b00220edc87d8241054e14a430283b503aa05441fa83ff218e2fa4134826b0b721c2c2a88251028e14244ef8abf020e130c141873104120c846cb44c395021304549893b0c5e2a62260c52d074616745c58cff131112d6314808b133112a62ea8116891b0f4c2e7448584de00fc3b0818486a317ac2f180b086830d34112812f19ee354c09b85750a4d06f60c5825f031102c61a080b1067d006e00d81bc863b123c24380bc837b368462140b18d0e288200dc01103aa181429483510022021487d81bd0036133430283bb1ff20e5486389df063a02c200dc5290c0a075400d8351876229741348806803714a430281d5141e0eec7fc84c9072a431c01f89df1c36006c18e818a837b004487d85290c0a02140ea83b9075e132452e872f04d200fc2a880290a122afc4ef84a9020e0d4411287d11abe340469c8527037a15fc28943518c0a00441dc84c921f614a41d78a5d007e07541348029157e02145258351015202e41134351802243ec1d781d50c0a14a452e826900521cbc1dc84c9007e277c0838abf0aa212a40c5832106ba14240428e33090a2f842468da91a0234e46ed83510abd12364b38ba112b6409459a448580220ebc71985c717d10d8e085836288db183c668437189ea13dc5a643638b1a442a199c6610b650cb62d0851c86370ca4276430b8b3a1dda008c01104e90a7e2b6857b0b42275213ac13104e90a462b6857b02460b9c4ea428793ce15d45c9427593ea15d45d841b996be15d44e941318ada15ec4fd41238ada1e1a04ac3630c260d8c3b389c680bb166c4cb4055989a0a1c6b34049893e17ba008c7dd01660044024805d040e200410380550129017602480b30fba004426381d500ba048c134855506660c840dc81f9075212340c44123826202cc3ee8011009201742e085bf098e075413a8407038e3054357805b028e048c3d680bc84eb02cc3ee80110092017426381d507b2154c0dc81f907ee310424684b506e106e609880b300221f74024805d0b7e16e42e0860503aa0e0418087f50c7217bc6fd8360826302cc3ee8011009201742e085bf098e0754248800d1f0e04c41908e13031904c602481d501661f74008805d0b821fe40ff85bf09223e1c09881c7182a1abc091830a8263075405987dd0022012402e85bf09221efc2e08f87098e16e413a87f9001a122c3de8605078a154c1fd8c41031a042c18d85ef092a1e9c260405d898e18140ea87af0d46017204ac1d5098e02543fc85cf0c0a1e5c2b1870113d217a429a8533090a12340c340958c0a075413587af0ac501560ea84c70c0a0152024c0b30fba00440ea80490262052404a8bfb075209a42aa8806826302cc3ee80110092171c2df85c1098e075405e805b080e0f643d08095090a1ef43d98cfb1ad604c204ac3d90f421cbc6a7404981661f7400884c70c0a075402a804880bb15841ec880680ab155c3d78560809318140ea85630b6a0d140a386ae802300442df80490a22081c00880490b7e14442848201040a0d34302833b067e025413483050e2213aa024c7dd00221814024805d04d2155419681d500a9017602e81d50fba00442e0804906ca1ef41a681c7183614d42998203070206e4148405d83aa181405980110b7e1704024834d07b21e842a9805d164e3e1c3978340852318243a5904b10b63bc202ec3011a81015637185ee809300443ee8605009209a42aa8055093e3f642f783050e21015630280b30fba00442df804904d216e41a680550f7a18243d987430e821d2438286ff0e26017426184d51745017602e83b30e121f0202ec1d50dea23a2024c0b3069a18140ea833d182a0f643974011869a02cc3ee8605002201742e7829f040e11b42b085e90a02081c76685090f6601241d9885b1d860a42236c3db0a210a7e1a680110c0a202474f8561067e17a445982051422142202ec60503aa12245b787d30a2209a4102856b067e158418283d900510046059834d0fba181400880bb017212241ed846d0fbe3a7c08b8381067e22cc49283b30fed00463de801106ca01742e782e10c121d2c36787d680bb004405987dd069a0a7c199826b03aa1fe40fc81ff07fe01723d3caed17422c5483a8a9b0eee14f457e405d924a0174026853191fe374a14fc6050aca16d41a088b304060fcc2e7814b86c23b32008c0b30fba1ef41a686050be2075400882690faa173c4048e9f0ac20cfc298853311660154545860907661d0c14f8ec30f4e052c37a429f853e22f2404c1d501661f741a680110aaf09a41ec8557100f1b8c3aa47d5869a0044134826b016618140ea87f90faa3a7c2b0833f0a66052e0a580288023181400848018b7e14423fcc489092202f23fbc5bf07b61f7c05185608feb0a0c08747df8b7e0f6c23c42838e6202f437a82828fbb1ef430487430dee1ecc56b87d882db0cf40b683448fb327942bd8b82859f0b3c31d47d78712412a3eac3f301651f4e288820510a51f4670f8b9511fd1f065458a350eed1efe1bb83790179130626087b28f7b17f43d9cb970af627aa3d7c5350f5d1ec62848511040213aa3d7c5e90a66123425c46a1840a1a823d5c32909c90156180805506b902ce059857f0f551eb60ff830a8f5715e44fa431186222aaa3d3ca350e491e7627d90c48f2f16fc1ed8564879b) (ReplayFast.packedGroup 6 0x1acc13985ff0eee182c5e98aab04962d72139c0b1002209cc18541c5816217c41c487250e4e1b2472483b3063207142bd8a0514de146476441c5934a071417c8ac71236046c4ee43198616149c18c452d80221ddc2ff852d136909ce2968273121e267477c88d28a4f182c00885270af6280c53286531285149e4ce85d1135d09ce30585f10e4e1be438b8259002209cc18c84c7012214b4293890e8a5b00442bd8a0307462992293c99d135e26ac1258079194d09ce00882730ef6325c4a14273802209cc2bd8cff14c909ce139899c898326d42bd8adc8713182c6f38780863300446cc8acc8617004456d857b136502c626088f70982149c1858389098202cc1dc85a9016214b42ce84ff063114b626089cb0aea2d0218cc319041a2712185c4c10a4e0e242608095077215cc2bf801113ee26c448e89d509f2182c2ff830a814717c430480a30e850e2629683888a4f021404a43898a4e13041c4453189fa046c69345278a4e14b604280b28a4f130447b84c10fde1304008857f0ae626c42ff86090e861aac66f891c871323dc3f78773204a16a218cc011135215d4560428f9bee1d2c36787410d6a17fc1b385a71b5a0c641c4828f0d06086471c448d85661232289ca3318a60fbc6e344c380f2046c00044c1816643ec1208011098215fc62544c1802212164da8fbd13490f365498fbd15a106de35586f7036e12b21e3ccd1149a125c08d8a6086a313d433986090e861bdc7218ad506a23ef424b8a9886e32c8c5da8a5315fa0a342d343418d5e158a19fc103067d0b5639881dc850714a4863839514b905b60b68a2904f9094e1d882528243051c090864a84d3182c5dd42538a52201a104c4c9031505ee4918575130902c64e185751655028e30587251cb61ba200dc1d50e15004600d8011076e05ec05180b10412004400d83b503aa054413488f30a56300c7b382530256164c5ad8c1084d308240bd80a3048202c4008801b076a07540a88269021e2c6c2b44269926218243a186ab09960d345ec817703aa0f342b48025086214246e98b9b17421b2c47f417b803600441db80a301620824008801b076a05ec2958269122e3d9c1288e410b2606a4608426991e6094e49881770c121d0c37b86ab04822e6c2568e430bb21ddc2a984ad0bbe14b20bdc0a3048202c4104801100360ed40ea815102f615a40128431028e048458d89310c121d0c37b86ab129e05dc5cd8777078e04240c8855d0b3a34720bdc93102ee043c289417786e213d427b857513a1028e05882090022006c1da81d502a2150c60783b7075617a42f1817b0862028c284817704a60d3426580f701fe33dc69a8dd31b9a23fc5d084d3022a2df20bbc0110036082405883b71262303c1d583b502f610c454085430a5e178c2f481d502a2051c0908109033e06941348177017609bc1c0834482ef075414185cf0dea05da141cfcf1e3e0d12134c6090e921c4c23d83ff0802214429340b1803600441db80b10412132c1a0417b83aa3d6438540b1803600441db80b082ef332c31283448163004400d83b5201e08240ea8151016212240bd8241126218243a186f70a820a0c2b4814704d2155c413817684d324c430487430d56090413442839892173c2dd828282f702c405c80a90176004400d83b5201e08240ea81510a863d6404685e30e9e09bc0a3834506ca0e04498856b0c121d0c3a582bd0dee1b3c170855707122c62058c01100360ed4807820903aa05442988569028e02c4120817b05aa193c71a84c285ab004405882410412006c1da89310c121d0c355900f04d32e6c30487430dee1aac1a881b79c86177c1868a9882f724c42aa417789822a4a058c011003607540a883b5041214c42b480b1028e00942a18c0f0bd2178c215817b068a26340bb87bf09220bcc2e741778a8617a40ea856902ee06dc084417b99fa0b5415a417783aa15a401283e702f605dc6a882ba835703644cc40b18036075400885310ad2051c1da900f0412054413480b11262150c2f28241090a38d4299810b0212365c0d583270dea0ae2242c2411262004414e900f090a155608586090e861bdc2588b15152514767e79092890b365c24287610a3914ce30487430dee12c42998b151556167453e41b783fe06dc72b84e48a63004400d83b5201e08240ea81510be214c4498856b04821554141456b8c121d0c37b801103aa150c607874f028e155c51886470eed155e12d84b11c86042c3278a9519fe25ca298c01100360ed480782090be224c42ab8c0f1ece090429845579262144a2aacf670a63102429885330c2225c4521903916a5154e5b8857513b514ce1d18a928a6317c430483510e8617642ef84970d561c94296c30d14fe1694505451d9b2e29b419d451395160f36223877686a33f94256426983aa0d440a3874e84130824008801b0c0a43ec26a8529076e07540a8834d13be350426582690086154455f81030a121fec298420980360044294851d0c0a43ec26a82a703aa08241e687310a4e15a4008801b03aa054428989de8a4f0484525451d8c0a170413585628a27125400d8011076e0ed4683810f15163a74223877719a217f45bb44d587ee00fc86343cd8022006c1da81d502a2181429483cd053a15441db8d0721f6090426143cd8022006c1db90fb04820ed46838283a01e)) (q (ReplayFast.packedGroup 6 0x114c6dd83f504990516395811705620d82065c29f037216744f88575175900660bd81bb00ba0a5c05883e9002207540658349028a06dc2b4829d004a09c4218842f02ee02ec05c844f07061cf40cf801904823b1418c8dbf1b7a32d421b80c705ba120a00cc011017602e41c1853b00221ff430487430dee00643e6838d0aea2d5a00cc3e91b8236fc6bc8d6708060064626419f80ba05140db817b016207542b48025002205dc05d80b907060a7439e828e82ef004402e817b019605140db80b103aa15a40f98025086210bc14e827101d60d240dd837d05320bc437a85c903be067c143817704823b140ec81fb059e0c663e6857509090b3e6df8dbd1b8634cc0028cb482ef017400881450ffa18243a186f702ee0df40bd80b103aa06dc2b4829d04e20d242a1840307ea17a42f5877d11ea27ec0858d2509620e3214cc05d016200440bd81d50ad207cc14e828f84e20d2415a8241090a00441be85750f9a35e413f8daa83e706946a441b784ea0516008805d01960d240bd80b103aa15140db8569054e0a7487d8025086210ac0a282f105e61bd47608ec508c6077c723837d1d06132c62a8dcd1b0237446e080cd059d051687d8241016201740ea8569053a0a9c008834902f6173c2e0826d0a120c641be82b9010602f40a28e8307e505160cf8145174d06de0db85c903e50716136823b0ee906de0f985c10b7e01742a28011069205ec14b80b1078e0a64198825106fa36ac6bc827f036e412c0e2828f13fd0a660ea80bd01060a62198c01103aa068433986090e861bdc198835d0ace0f6439543318662042c3ec8c650f650f1e1368235056907ce02e801101960d2405885cf05e207cc1ed879704961e8c13641f380ba173c2a280b10022075437a81df013216d42b288cb0eea09441be824d1b7e36f46bc8dc507fa0b4462680cd0c7502662e781d500ba1bd41788545052e0044136823b004e08b43ba842b04a20df46df8dbd1b8a366c22b80988197171c02e83c7053a0044058817b03aa15a40128431091210ac5408349019609c424883e903e60bc437a84471d8a391c74183e7099637246e68c551baa36046cf839305021cfa231c3090521111e1f48e130a1a0ffc3be8dc91b9a37546c0875f1ad107ce02e83c7053a0044058817b03aa15a40128431091210ac5408349019609c40f98241063200441a480b1050e10141f9c98309090c660128319034a189a0f9c05d053a004413880b119ca14341ff89fb1b9215246ea40cb853a0fa400885450a5243ec1f98e1307fe159c36f85ef0bf2032c2e584d9130637246e68c551b621a446c040cb9c26151423d80110aca1734737826d057e37246e68c551baa29ac6d886651b8200f422c80cb03e50f1e2e683c700b9103615a805c878f0ad47928254873b2f042b2439b87f600fc2b243718f8a37021a9c40707b20f021a8c4890b7e1e5c2e7808d012d0d2e0d7831a862306bc18884e90bda1562188c1af09d50b9e08b844c85231dd437a417b802219cc02e80b103aa1f742b48291062218243a586cf06320d940bd8e5505cd0c66012874c8623004433986090e961b3c0bd834b05ce084c1c58dad0f9a15d44dd42e789f229cc8128b1885231f7400890fb04820d441e6428786fa36046e08dd50a961f32126c01104a20932091c12305220b9c0dc412382460a1a051c4f51625017605880a306220edc18c84471d3a043c545805d0022299a1a5c01115be15d44da431986220ed4058431180ba09d2139c56d0af626f2051c05d016209d40bd84f9076a028a134c1b106c104360d88d48814705ec22380110ffa299c0518d1704d1017602e810f016204341db8273146a2a2c2968b650af613dc4ec4273821a0ecc058410d84e602c41da8e9d02190c2e27b84f515890be627a8b1884e70434131c4f50fb104662b288cb023106de00884c0821b043402e810f0022098c87d82410ce618243a181b70799098e5458a350a59092e2e78e590ac9046627285e50989043602e810f01620ed412882630be20c2c125810d06a6175c08c42638bfe2a2c3bb8df70e860dc44ae859b14b1097623181f284a300443e4857b209607141b389b4838b26ec2bd8afc82330e24185824b0b3e1dda086c011134e15ec558405d8a8a02c402e83b7076a0a9c87d8c610122090412e8251045a19c48078011021a287c50a85f1023228c45278a3e823324ac17c8530821b14ec0868119002219cc7de8aab014624ea08cc0110232297c4968a091a760f1a08cc5f1023224fc4a2893d1282182c2cf834a823304645188acf158a182c13182e5156d046608d8001062601e41cd859f1591043605883e90022160c38f81c50be209cc555890d0f6e267c69d89a100f240e4000840d021a046430e42738be241ac3598e49062209cc48f860b0b3e1c9a188ca3113c2182c30b4273823600041cd80790b3e275a0e2c90f133a26b426189aa80bb01740e282730af613e4493427389f2242a0e2c0b1038a15ec4b083b312d107160e2827309f2246a139c0b104e60c4429f890d09fe267a188c9d709fe247a139c3b30d89071600884f9121d01760e28311146a09cc02e857b124e02c41d990251479017602e899484e702c42cf85a312fe0ecc8128b7e838b071412585ff07121dda125c011143215ec4c741c580220d240e28259073a) (ReplayFast.packedGroup 6 0x1bc22c8ea68c77341c00c432f9d220cba30ec3610bd6165a2f0d093081a02c439582df0905031606285e088bf0d6481443ed8cba1b4c25e845f0efe1f3a0facbdf0c3a0fb464841dd83ba076c0fa88aa8b2317942c846279d9a0ae2312c959145a0b943ca461d8d0234b43408c9519ad184e510835a8a37183428d433f867e17ba2ecc31d0899015e11a80568baf28042b88bbc865b17cc19645d5930e046c5c445d189f224822e2c4f51711170627a89e28b6b290408d89288b5f102435345a9842626122d3c4f5171916462f485ed1a810b5624d82d48b1b13d458b458389ee2db2143c4f9050d15fe27a8a4285fb13d417e456b84e6043a197c301065d058e0b1833a8a7b02dc05c85c48747341c04a41318032341c09842fd89de2c42139cff70bd209ca177ca0d02f509ce21090f11a360c4417742319f2611320efc02704a9015600c8d0700aa15ec2b681d500320e8c2aa89b1154e077c5d240558032341c1d185790a760bf400c857f20fe15ac2b6827300aa2bfc2d78ba480ab15b42f983b300aa160c30782310d761af472486170a7a3aea2c1ccff15e515fe00c856d1a0e26122b5c3a30ada15e429d82fd128e0064245856b084215fc56f85b90b9e19cc1708fc88aff2abc55d81930e0e2ae22b5c57b0ada00647b889b08ac3106c2ca40d9856a0aec20680710e5602c442a80d88abb1034058455b8e56154a2abce610aab10842cb85e90db50e8e1de8241074615547de8aca8aab2a241d1d07f077a09042d084f70745154e1ad872305690ef600c84d91a0e09d2143c4f7050d09e629a827885ab183439442d395c20b5212ec2d304b90d2e055834a82f741f41de40d981b205ea094c1291ffd14fe2ac85108a6724ec03c8a888a5b109408b45278e221eaa132c26514e5146605d8e6886072afc0964279860609e2286c4771fe1110627f84408a0f1dac1ae44fb92ca169449544d9981e0062262c8910f161652261c4c317650e865b187da830706040c183a089872ee42b889fc890b178c2f28e05090913065ba8b8507962cca259c5f31c5512c62c985950a6e10a2250ceef1871124604e8592890b3b8425984e683df00a421381ee80931de402442318ab60644118420f842e083a024c6b70091083e475820f12a1120e1ad8775070511d68068f410b21111e22388ce86673e4c19944638352129421384ea881b14dc206445192922bc403c8a22888f084c47544319cca02741c4441fa16a40342ca43d98a120f62206c41f0b2d0ff6237859487e7284427343d99ba60f1e5d58503173d0ea67a98be087431a7c211438d871a30c21cec39d0a9615346e5439d9af615246c2438d9af60fb46bf43898b26165403a86b686e700b4015800086a3372c2a68d848547127c151839709d50cc618084750e5d0cbe80f86af0ea90c6675e86f51a8e02f216ec56901090b463bc8ef6859f3f1c3cf42c989ee2baa151c49f0e72249214fce23022d0a661db84ca851f1c445c8428789de257a142c5f71cb5025604a8688828717f4250407b818201ea00fc01f028505c6064817084f70ebc39042678a6a1a8a128c0e508a10936012843084970cbc283422f8bee0a8a056c0ad0b25084601b8e7083bf183442441c5806e32920dcc4f91ff506de27f9038833f080c62d417b80e21d5a0bbc3ef181100160f6800482ab2d643a841458c1e4212091c4fb0741032e27c881081632d643a6409789de25f2040c4f509ee274202ec2b32029015627a84f912d5006600c80b10766006405883b707120154065812280ab01740bd801901620edc2a28011069202042e0805504a20df40bb40558102006405883b700aa004412a80971c8202660ff8ee4812f1dc412a408180aa006402e817b00220d2405883b7028a09441be81b680ab006402e817b00220d2405883b70a8a067c128837d0372004402e817b016200640cf837d06920edc1288d671b7e15146e280550aca35e413d90bb1d0a18cc1fb82c918990156008805d02f602c400c8081033e0df41a483b704a236fc6e284570b9e0bcc1788545052e09b404b86a51b36008c013822d0a6a026434c80b907b616240aa85611b7a179421785d50ec6139c741909700aa1d920cfce4f028b07542e782f1033e05143cb8290828b071413683830ee1020602e817b00220d2400c80b1076e1514040825106fa05140db81b98b8205de2e48dbf052e36ac1e388e901a635e411682c302ed06de6df83e903aa173c1258dc505e20bcc7628e5907b6115c05e8cb51af2077c063837307ee31320a2c1b70b82004402e817b01020df400c80b1076e09441a48d671b7e15142e482971b560f1c47480d3050a35e41168144836f0044040837d003202c41db82510692359c1d9801100ba05ec040837d0692006405883b704a236fc6e284570b9e0bcc2a281d506a2026404686f51af232d40ef82d104f608bc03480c71d1d020604085c9003202c41d9805d00220204178819f05e602c40ea83510521020600c80b1076e10341d98c1d002207540408211004e023438d874c833f17b42f390a70b6905ee058805d003200441db85cd0b8e0e741e3826711d105de13f8f4c828b0b0c7a64081875200a200cc019016205ec02e848b074e0ed45c88089086607540a2801106fa09440dd829707d20d246df8cb5018e020432486f30906)))) (q (q (q (ReplayFast.packedGroup 6 0x74070803102a6014400880e71afa05741ce85651779039e21b80e6800b011c69f816119e232ac0ab88b31a6207040fb814f01d600141fa8d80800b3d847128d83000a35f20aec2d908e23c9a07bc0f7037632ac02881571d0630c40158d6f13060fc444786350c8201ec6b640f782ae011c1128d3e81cf031c3c1807c81c7039c68540e188ae11546c287471b05011e0238c3101bb055c0288e82808f011c1058d8102be33c40ae80f702ae1a32062c5151afd02fe0f281e31af2092c68540518cc201446bd80a91f723602028c0a5014e02a40288d7f1b06145469f86ef195607c46be80c5014a029c05480511afe145469f86ef1956038c6b781e7014a029c05480511afe145469f86ef19560374618845501c202fc3c1873483e301446bf85151a7e038c6b780a5014e02a43778cab01ba30c422a80e1072610dc0f386850c8618fc75286d10f0a140c20841e7853635b2062c0e31ade03746188069007a01446bf845501c202fc05480a5086635b41cb82c10856161406286931d261a5c31b864d213e0f7c0f68d0b02ae22e469840c585360b0401e8293045a1c440f380c503da07c469880ff1a15079e31b80e985120f72073c8b31a6103866c080e101523ee2070c0511afe0fac6bd405180a2171c6c24051978235ec23080e71ade0b1c0708c31006e036c655802b00d2039469f80bf014a03a4688863705120844028815702ba3acc67840e981ca34fc0f386611b05028e3438a848103086c05182f9010203a4146863105ca3b52074c0e9045e2aaa074c0a3045e006404080e90b19028e8118081052e08bc0878019014508be74e90230476358c74e84211ee2090c2b88ed48437086c117424389ea2e1a10dc0110b4d03a62e280e90b8107760d481dc810315fc04085a6814713d457a4081a046004400c808105fa2c241308089084209cc051844d0af2122c3b740818032004481182430616098c3c684d9122e10fc120821b20d6264c04083670d5209fc2e94263848615ec0404243a0460984131423b84c218aa117c4f515a1086e27a82c8841b175455541f590ca1aa43818c451f8107be0c08224839708bc0e586770cf2219c72486cd06260a941c741dd8d16311a0ecc261113d06de352908b183a172435f41b38c1e05141208c170141068e2fa830e818706c40f7409f8c8a10e421d845b00de030c57d809f0436090c14582e31c01060e16d83211d8208ec241837c821317a42f5810882ef01b47be416d81923ac4325416389a2142209ac5b5142504ae14c84cc8253077c21441198a56245c05680131c1903a617280e881fb181412983011f1d03a612282ad0d3a306206aca7b1d762ba2032c39700ca227c2174065872e192408c85cf08e2163c21585430b72015c32481190b9e163c07483b7010a0e5c238842b0b72107c06a892500ca150c05880fd0cc22aa207ec3b70482024407e8ec316c204a46568cbd19760fac2a68b44825314cc22881450e660bec65b84fa81fb04d43e6857310c103a632481190b9e0e5c238842b0b7202c403283bb069203a40948d8101fa36c2094c4031306270207ec27f138103a66e08dab1af236fc32b84030586034c6dd8c4d08a605da032c0d50c9204642e7858f0a860e5c238842b0b7204a403280750e5e02c4120842b01d20d345c740658c9204642e784710b1e0e5c21585b901aa04a44488925076e1984266806501f904a62a18075072e22443978241085610240948925076e1984796880b00c2023455480fd096e04ac0fa89230aee2612095c20d036e17dc0088b05165a18944e641298a8602c412083bb01d217940b640e989ce17bc3308f2d0bf203a40ec88f3011d03a68078aa9025503561cb86490232173c06a82b908e210ac2dc858f0a86138c08282e9112217e464f80b101d20edc04281291f3e0cec60181b30f6a029403080fd096e16a417a818312b503f65f0866481d302c41dd82b90a8609042e785bd01d203f40b182d303b9058e807812b88da194c2af831281fb38a407e8163025503a62a182410b9e16e413e84cb092e05d407e8d4d01d2068c21840d58c9204642e7839708e210ac2c7854309c6041417485f9193e02c412082ef014a035484b8673076e125e74e82f50846157c479846d092e2c0c57c8af71006390a24bc1451d761acc3a5860916da169452d446d95322a4c50a8a8914d2125c2d2846c8abf157c3298b9b1d762a64556862f1275194e35886b30df61d2c3048653173d19ce32485cf05da0e5c238842b0b7202142d4866580222d222d4c2f50ed215dc2d48b2485eb004450042e98c9204642e7839708e210ac2c7854309c604142e785b90c0d04661cb807505ea327c27182e90cca14a43aa8e591a1210ac23881188ccb0ba417a8c9f072e01d43328a0d0ce231246bb842a8ce3093c01446658cca0ba412085c921260064807898b1ae22faa1b9c37300a5199e109898a8ccb172484983b70a5f006470142e98a860e5c607842b0a5e0bd42718c9f181e02a4174808d05763122329ce4317190bd62e482f48c9f31341408d788a6714cc50a42f5872e01d43339093017602a423782a309ce401c253856905e90bbe047808d049e0bba324c64906a904a62668128820b17bc71381050e2106de1068a79125e29d450385f1036d192e06480588c93171c8494647807a) (ReplayFast.packedGroup 6 0xc46be8d7b08b200f40038d3f00de00143e78d831b0207ec02f8c31071a00b4029802b0c65001e00380c5002a384c0748c30806f36141668d6c802b36040228d3100e600540fe8037110630c201bc0311afa001c22d800319e200140288037005a032402986330da61b4402782bf017a11ac2338d851af60e4c3c28b690a0616ac20a4015800e000c67880051a160054618802d0192014c31983ed01cd00566c083ff041600c46be80151956112c02c8b36808b360400380311afa000c678800501de134c0b383d5186219b47078e9702de342c3e780e6800f36046c18c2f000e0114038807d071a229465540719b0611a40038051092601140188d7d185e35ec2258cab00e23d740b7801480e30fbc61840459b06001c0018cf1000a01440478c31005a032402986350c8201c423484930866112c0224071800a000c6788d83011e30c401680c900a618cc334865d0c6e00c46be8c2f1af6116401e806f00fa32ac0388d0b01da078c09e8715013e08041038d311af20dbc79b40719b0601f46558071000e2cdc6178d7b006235f422c8393000a000c678808f186200b406480530c661b4c1e786010c6e00f4037805117aa2f5c102809f03c202fc0f28d311af203fc80b86e5066e3614777854f005208b430c80f101e63c2424e409f80e200c46be8459007a01bc02880f70e29023e003808b80a2018203ec00319e2070c004400787d200c46be8c2f1af60e4c22c803d000633c4002805107fe100c6bf8c3101a200b402981d5000e18cc36983cf073a1b946bc81e5123235b2023c17f142d00c66c0800319e200140458cab00fa35ec0238d7f0012031c0e181c11a7e34c402f8c31071a0dcc319808f1a160fb4018408f81fe04e2023c0471b01022e1cb8d81000633c40028051089202340dd802f186200b404f83e907fe35fc06680530c6a196404583c10956131c08f80ed01de038a045c0510892023c14e87110116360404f83e907fe35fc017807d1af630c406680070e5a114c0288449011a11bc2388a0d1b0a0e746eb85850b59022e6c0809f00a21124047829d0e2200140018cf1005e30c401683e907fe35fc06680530c6602341cb90af085628340d3808a813f0144224808d072e0eec14a82ca805f01440178d80811716140dd867d08de34c403a800300a2075c0fd8d6d1ef635e437283f3096101ee395836080630e146c140099b020024028802f88060182004cd7f000633c40188005186201ec1ef80090c6610cc21b86691afa01d403e8d7b0116360c64f8c571a6213441ea802f1a7d022e002851507da34fc02e8d0a80fb0fd4712407b9afe0fc46184047888a011a017c00319e2070407786330c6a19a4320819b000633c40e081ed03d6360c6bc846f0e0200ba02ec05d02d6360202ec1f700a208a200ac00319e2070c01880051a1603b400a865b023e12ac6c084050991016668580031c1e2f040c48d7b04ee32e201cc0510071005600a800319e2014432188930866100401cc3170946330a00ac1e3000633c40768039038600c4037800500a22f545eb81590cbe3a5c71786410cb219fc449811f023a10cc25584010776128c1c88d83013e0052023c46500a204ea022c893195500be6b6807b1add00ae0f480050cba19a438a8e87206e0afc1b78315069e0dec6bc400987be03047c24003800603841ff8d8080073604070800307ea35ea001c0eb02ea34fc0b28d0b03c605e461880371afe034407083e9008e02045ea845302e212f425d8d8303aa0504698806b000e190c3368ea7001235bc0018cab005606fc03e843d18b240f4353400980a200241628d850dca35e2001c0eb02f230c401b81751a7e059468581e31afe03440708171097a360c0a08d3100d6114c1f480071d4e0afc33680f5097612fc1e28047010200140288bd517ae016432586330da619741a180031ac200bc02e8d7d08920e5c62b84dd008a426202ec08107262da40e2854705fe0f24311883513c5000e1f4864b0c6619741a182e103c6022c159805d0376000c1da816d206e08e41b68d43003216c202ccec50ef9001e1e28c31000a3a9431b83df00a60164655800713061df439d839d05b23b120a0cc31006e03841f48005193e08046be81410c6e0f7c02c8cab13061df40e8808a8283075422980510c8e03de15f80bd08ee36140bb8d6c81d7011c26540e1808e3faa06ecd9107bd011e25b8d80800b36040238d3f02ae08940028d7f01ba30c407080e987de039e5e08d7a81c3039c0dd80471a7e00146bf80e101d203ac19c834681d736140708cab01ba30c4060803700d200146bf80471a7e055c2b2839d1392260c44b8d7904ba09446c140e981c232ac06e8c31005603040028d7f008e34fc2e5846b1ade3b8c07484331f09039e00283ff1afd03860238d3f01c2074c67880e71862056c6858d81000a05046bf40e7800a35fc0ab90b7080a3602070c0471a7e055c02882231da230c40238d3f02ae07dc685815b1f3233c2002c0471a7e055c1128005008e34fc0ab805103a633c40708c3102b6234468540e19da2001607080b91b023ee465580471a7e03840fd8d83000a342c0fc8d7901ee00e406380690b9236141ce825c81c303dc02382b71a7d00160ab8005099a3602002c3e9000a011c69f816119e232ac0ab88b31a62070407b81f7029e)) (q (ReplayFast.packedGroup 6 0x19d409c808b006e41ac61a811d1066245c41240378e0a1ae409c885900ce01b440987f101ea37bc01b87f28117208445f813f00de01ac3828fc108661ae43558675027201a461a879d07f20c3417b808b112a04b40ee87a8811704e4033824f0116239c086879302421c2c042413f88661ae4355869b027222fc033888109b2090409e87e9100a41ac61a882d011620f209ec06900da0a8209ac6e7026a222a09dc4f309b504e600c88be826f22fc2ff85fd105d04d603780690b423ff207bc6b90cea01ac0348c3501ed04b64098c351085043638286b900d601bc07a812d186a0432096c7050d7220f461a80f4823b01ac034879107f220b2089c7e50e0a1aac34d806b00de01a40368241055e0c3430a859f0b4a177c422883909b63d9c2108840821b3f0442040f580d601bc07a40f787f21e4a07ac8051f822032079c83900ba21e2078c24d05b903be36b861d01321652076c7071bda0644204861c81d7258c1098b0c81d326fc109892081cf044c67040e3841e111a070c143173d037611b8fb71c8100e60d4803881a30ebc0ef40cd84820c6202ece1d00b9014e02984a881930c142fd40c788de14b2062ce650921023e27f808e818303ec09640bf8a6a1e3a053c1ff08bd027e1688080812b0fa41d44093a0fa149a047c5a50885022e18080370265021e60e81b480fb2ff470040738a5638742cb87110bc238d2038c7bf184d017e0408ef480bb00dc08c4059898e24241db84c7120615b431d890480a7001414f40519426290409a81a2808f127c7fc40458236068a00bc3010a0d002e0c981f4800b398400283ad0016127c1dc83b3002e1cac2b58639008e156419940058aae00140288027077e122c0228535008e002c2b58058808b00140288027077e122c02283c5001615ac029878f008e016622681ab0b65014e023848b060e002c2b585b3014e120a028c10d1cc21c442938311001615ac1994005808a0f1473083af0e560014134827a800b39841d7872b0d820d842a081b100521a1c0588051090e123c2e387bf0aca00641a4800480a3011c005856b0b66002c2b5871b038e12d433082e6808f045c7308050808b002c2b580451d6e384c2268421008e045a022c00b008a011e2b58e610cc218a402380518842106420e82b116de1cac1ae4047862208c2022c00b0ad639847bf8557008a30fc0d78527004e0c1c11a823d0d0e0efc058848b05b60e0c13c8335217211342d98ed7133100be01789be808b01140058e6104b2011c2f485ed047e0ca2023cfef1ac9011600586c1076a0ebc573811709ca02c41c383651cd613246e48d8d1bba31746d2834900220a045948bbf0b0e00ba00fc24713ea294c1228aa48017007c01e800b008a02240e684df0f610116730801f007a011415981cd036209ec170800b08e602ec04484df0622155c0238331065e0d6c1b28ad9012a0ecc040801109862a5c5de805113ea2f344df40518ae22eda027c6671651011e73081b104f60e0c24180b10ace0e9c04a4045801611dc24385ce803f106400584e100ea007c51386f4800b000c0028bbc803f007c00584e1056a3904388401f8016107420c802316de0552005d07d0aaa045c7bf907d189e0c4427484e51fb217942f485ed094a00f404380b1005234bc02285c905e21bd42e682b3119211e42418183003e067c1fa83f7062a0fa40058d4d1a2a354c67b851718a9011662784e909ca129483e803d0162021c6978f7f00523f642f685e5092a0c442aa82b51a9a093c11a80451eda011c42a85cf0b7e00440408241152e2ef402980510806013c6c984231345013e04087bb009e0832029cb81171214842cd84b280a32ef454b808117a21eec261804f170215c44f1404f895a334437e859b03722602023c0bd05be173a022c03d189e0f4a01ecdb3057100e63618360806f14ac2cb824f1c6a109c014403183220d9485e402f93fa182c087876d124100b600c834900572ef44308d24802b04dc67b4009800a00ba003cd950a9a378a002c54b06a1000e6c0800507ea000a002cd8100060e5471984731b062f046bf8a2b1cd600bc61880071a7e00c46be8005001205ac4598ce70b2234c427684d307e223ba004c00308e6360c5e08d7f089e1514685802f186203346c280311afa01bc6b69083059a1a5484f4003800e34fc02e8d7b000e34fc0288d0b0056000c25e8d831b0205fc11081bb1e76001c69f8cab008e0022001c0311afa35ec685801500061e141f4808b0055000e0018cf101da00c46be839308b2001402886d50db21b8471784130f9e0bac6b98d831a6235e403986e5210500ae6858d7b006235f40018cf1000a30c40168037007200ac3c2403998620fbc6bd4037986200546858d7b000e34fc25e8d8303f600dc7c9838c806f000c678802d006235f46bd8459000a00dc6bf80cd0de2014a01bc007027e34fa015c6d90dba38bc31e80931841005668580151afe10cc6bd80071a7e00dc655802b1b0200c46be800507fe00e41f780dc806f342c00a8d7f0866001c69f83d31b020ffc771846b0aca021404a4015886600c46be80071a7e10dc655832705da06ec6988015019a00ae618805f1b0100560f4800319e203b46bd80071a7e00c46be80150cbe3a5c335864703360afc2698d8303f61bbc23b8036802b11ec0018cf101da) (ReplayFast.packedGroup 6 0xd4013401b80ce17ac18485690035019e14e85590a7e3e4c239847720ca184a01ac1fb0cc2142472f80f1044d009e00b8509004e397c2b48309094e06c42ac83f2804f005c2848005006a02bc0134063982a159423b853e804f005c28480050cc2128c0238035018e11dc43885cf09d638540d8874f004d00fe26488c4804f06c42a186710762386c09684c9031e405c1958323004d00d6284804718c21ec2010c4730a2214fc05585e7061215a41418e6a802f019c00b801b00420a0c2f38605006a0e5471980bb090500d61a480030032410c2b285bf052228044c1827f04be384c5b9402180ce005c00d8e6b007e0064010806307620d2426480351779018e5ac854306be1cac33881071491008601f8019002e39ac0338543022e0a7442a871b131a0184010806307061c344b68ee70b9d018e42a80de80431c6c42a8021004a0ec4068879b0926173c042806d0e0204b201fc01700ce0c04613806307620e647778f6b064a02142648e1b037a00fa031c37906023a442a1867106c2069408380ff01f2186c03180190225018e17990b1091a0ae201fc063044a03ca00dc29d003609c4180861280370a7400d902d06b602c41ca85668037150c01f829d1d220c04302801113be094c07e8759157e041c081826106ba3a241048068802f019c2a1829d0756005c0588a211cde3a2400d4017853a005c049cf7f0125005e06d806701520a9c1db83b507d2045c14b80f5026a2f041fb81330c0a004400d8303002e0f1c0368323030e055c1938504826b071c099c01906920f6207acfb9080615940e385c900320d244c18a0081b70eac06d40a9875602a406dc4cf0ad21cac58d40a987560ed408b829d0152036c42a871b07ce02344b6838301bf02ac1a5872b0265036e08b829d1d2215a406d81b10635036e05483b7076a03d42fa8e9106ee0de43fc836501be0b8400c80da81bf266455440a9875602c2033c81d00ce17242a082b480cf17a408b84e500ce215405c83650bd6410c29480a91cd6119c1da85690b9e0b840a581a5076e2b9c00880db850e253c594812f1be102a605484790b9a122424380850a82023415e40678bd6410c29485e30bd2045c14e80df073e139409986f50b9e019c3df80db0a820af2099c0df06f2019e00c823300cd04be5b6859d177d04b6264858a81ab2cdc5a48cfb0e861aac06a41219a02357c6638fa91a41038e1a6812f01c5047670e85e082270184113802e80a700140298117082e1564285410d85e63622078c26101e103de71a8f670ad2401a07ac011171902fe20184c8817b3aec2cc407d8c1a039a013c3011d2202c4013855080a309641de4037806e1932021c0371ce500be12b81851211006e0ea802f07561cbc4ef80bf0036041c1b083ab03aa1cbc3028529005e02fc00890fb09aa071c13589df0036040c19f8abf01ea0edc2658a6d1b2d00be30290fb09aa0eac0ea872f13be004429483f501ea1c2c13385b907b60754302852900220fd487d84d507561cbc4ef80f50e16099c021833d05be12bc10180bd06ca000c1db8ae7094219c412083b507d214ec2a2831518c228e42c080810a222a5c593871d189e00bc742805104fe01f207ac103157e1fec0c5890881e70134008890881db21545b740e7975600644f685751a0e2e92071c4cb19ed030e4b18b5516a2188457740ad95ce0edc56c407b81860d82037c261036d01b61a6806880d706a4087846300f501a6097822501c6039a033c3c71b1e2ef201bc8bf002200dc3a18066806f22fc008803700cf22fc09b8608806f208401b86b9109500de01b8067117e1b9c34d806f00d201b403584d9015a0dd43f385a1186502b6373806f00d21fb461d887880d71aac34d824120d601ac415813d0fc501ae00888be806f00dc1dc88bf026222b2033c859006e1d2c36786ab0272019c035840d0ab604e4033855510b203cc1208313061a042c17b836106b61dd41b2838b0416404c043406b82721aac45f806700d60ef4120830d05ee0d841ad81b10d7e004404c406b90b21d2c367813900d609042a985eb015901ae09c86ab006e22fc07987450e0a0c3483585df00d603d443980ed10e903d645f85f10b420044347883080d701ac037887902762252079c11904820c3417b83b90117017409940378cea216401b808b10de03d44408261059d022e01b8705117e01ac0378fc1011603dc0798131112903de037806b0e0a3f0435c8675027201a443a87ff186a0fe441c81dd0f3103d609888be81e71ae409c88bf00ce1554098812c811701bc03587051f82022c35c80f50a7604e43ff8875186a03ca07ac06f00d61c147e0867500d2098407a880d07f21e9207ac2610272019c2aa80f71041022e086808b0482047407a806f00d61c147e082410d721a6c42c806900da0aac17287b90f861f2c61a80050225047634d885900d201b43f482ab05ca1f1a086c69b10b201a4456810d0fd2421c3e3410d915a1a6c42c806900da03d41ba90870f7103d63f387e100de01ac3828fc10fd61ae433a813900d230d41fc87e504e61e22045cc0f027100de3a586cf117e04d409f803701161364456408b80de01ac3828fc10d721aac34d867510b201a4120813d0fd61f848358c3507f20c4c3f187e506c61e2201bc08b048200da045c3bd117d00de21986b90d56))) (q (q (ReplayFast.packedGroup 6 0x41c400687f9063a1d6c1e185950079002600481f907020b6c031c98301b500260fc80e5044e41c400683810a320b6c84582b51dc60e6c1fd8009022501460a28571015d000e0978ad90132182c096859b007a00fc031800300a20112031c5010c7203fa001c099025e2b64096859b007a00fc3058ec30e6e1c6430b867b020a000c0314105953a0162001c0991ffe042c1518c97032225e4001406381fe02f407381310131014676187530e2641ec0ce80ea807f04bc56c80990c1604b42cd803d000a025c30b9073076601141d6872b0afa038c0dc8050807b00fc0448063000a142408b803c80c700fc097809900c604b207dc1a701cd018e05f80b305f61a941208e44807f0264097812d0b36018c01f80d101f602cc05f8105036500fe061812f15b200fc05e809901ce03fc78e406381660264097812d0b36018c3058041020a3f8412480da80c704bc56c8099017a0c0403180e701fe04c624d8e0b018504be1dc82950035015e10981ca8007000c02b412d80062eda020c003008100be001802e8257000c48440e180060382075c00301d5013e001804e8227000c5de411180061302083c0030bad041600185828207000c1d041018006087207fc003078d03f6001866281f7000c43040f98006066207ac003152d03ce001887a81e3000c45d40e980062c32071c0031241037e0018a7081b7000c50040d58006296a068c0031651030e0018b6c817f000c58140bd80062e7a05dc00315c502de0018b8c8167000c55640b180062542057c003137102b6001898a8157000c522409980062efa049c0031345014600189be808f000c4ba40238006278a010c00312dd006650680e68023127c07340038032000c01088f30021008631d82748023011c0018021003238741db802301ee0ef412080510c7602f4359874b00221ff430440238046008600880208027004c07340518c76295a001c00300a1008e0088022800700441a480190c76008c001889e804304c4010405b80b6043a011c3b5004501ae1f18e251ee101a67488d0700e2009c206841f083616ec243847880cb0444071405d813a158202dc06b03b1015e6ef893880ab00ac5e540478022008a020caad05f62c0a013ce91184e01c437283fc8047006468380b3004e008c3fe8c0f04821b0430480e70e861bdc12d83cc804f02cc01190071ecd008e31d80b300320ee444f83490005008602a8adc802b039c68380038a56164c607852b00ae008c16f8003076e38742dd85c916de009c01081ff1dc2026404e83590082353417a8983017e016c00a857500d1009e2738c3706fa3c7c2c881490551008e36080268043138c7b340038d823d9c03286c1008e0084273802321260a74343852b08ea01140ff82df010a17241c18091000600445de854d0aee326c4cd40218046303c7b386c1008e389c2708e410041008e360804700461c440bd80ab0f61008e36080470a5601742728c0f09ce041430386c10046011c02e84e50a56024c60784e7020a02b407f8485067502b6607852b00ad0176607805d180502ae212850c80bb1b0402380ab0046147402e852b00ca12141d2837c815738747f884eb035a198404e405d9c3a155402e40a980c20ae2052c917002d028e2d1889c80e7101c13e83d7078101b629c8023060e00b40098fb680ab0c5402a806d0aea27d2036c0191a0e0c5402a8bb080cf034c10a851e80c7127c02040618106309c18087bf06c2209c0d286b6808b2d2400c8045167e04c45a4404d85e2422a022c66516922b0c53d852b0a8609047de403f83520a8a01ac4fd0089001e14e8073000d00b6183836080572f1c0f78bc8804f01947b34021890a019200dc019025e2f9c00b8aad160605141208e0c800f005c14e80190692001c0518ec1205a173c43083551b3637146de8589177d001e00b83490032000414e837d10c2370c1e381d501e20ca400383b500ca1392003c3491692001c0308c4d0c9e0fc42e889bf01d21ab2003c34900060bcc6d5827f1401000600c8509000202ac0788017053a02dc10382050172006c003802104de009c61e83550f61009e3038349073e00aa010c29d0a5215441e98bc10c0a0ae41368bf0800f142400080ab01e2005c14e80b7040e07ec052801b000e14a42a8860510c20d241368d4b01d2193c03084031b81001e00080b90156001c1f28f69004a15a2003c0010a7a02e45de829d016e09bc2848207040a0804052839d069230f4275866f1476018401f40018036005c14e8e570a12397c2888f93017611cc23b906501e209bc00085e90bc60fcc7cf8345005900067c9851108ee173c170829d002e02ec239906504de142472f80f108de150c7628329089a22c429783b7015a00645de8cd9000e00040618a86800f001c2a585491b1500060408a8b086a10dc39280010d921eec027838e8037397c00b8e570cc200d400d8e8300420d3400b812b01e601341b840218bd6179c350401b806a142433085eb0a86090400b801b0042018401382051ec23e4c28980d4804f063487b8184804315a407d81011b2d006e00d81510691006e03080f106920c7c39783b10259005e01380170036008403180670a7e11dc1a6839d00322ef2033c0170a12009c14e8e5f0bd60c041848543003203b4388867104560ec4036401b802e397c00d4027802e) (ReplayFast.packedGroup 6 0x1e1da84c904c2001c1d7806b004e008c68380b3022604440318012804f01747b3402380d2058c6f240138c2a18440558047163a046c02b4007876a341c00381130166011413080af01c6008c295800b0025003e0c8840900bd003632c8e9309ee36e40a2803300b204ac17d84ab0c1e06ec7eb83b7023e1254096800f032e37f4051829306ad001601885691ff1000e00280d10006009c0068007025a001404c859b01ea009401c80b2804f034400680ad000e04b400280990b3603d42f98026807300e401f4005800e04b468381130a420014613835b0612003436b8b590be600f406c8e0c807b179c17b85ed08120094363803d0091009e01c8026800f001c0028c26807f206405d403980de02da016c4950022140c27786a680530034267805b002f0034014860d007200b4028812d0b46005c30685dd0077168c44e80b2807300a40348039016e1264040800d021e014409685a30be600ec2d78f708077044c01c80b7025a01442b8803f012500e61d9800d0746043a016c081001a043c277809f007600e4016812514a9014600680d4807f00a4278860d007e291c096403f801a133c02d40298076133c006810f00520144029805f08ee180a014c00d021e00e4016872b005214fc00c40398072012402f403d80d202f407082d4801b003401d800506bd0036052812d0c1a13bc01e8099007e030c2d0800506b62c841af82f70b7616f40d080cd001900f601e803f018500f62c280a5025a00f42f980b7093201a470540538076018201fc0050aba1dc4267803f011225b40388053022e0c2464f828f0dda170a038c4cf011225b413085d9089a02e40d0848b03b6170c398814c807f00142ae803e80df02cc08d80ac80db004425c40698a0602f2022c577008901962be804480c70f2c022406189d2039a02fc4eb01cd017621080e680a310940734049884e039a01dc1a901cd00e625280e68063129c073402f89de146a013c5b700621db2012c4f90159005e00f84b2800b001400b800301a1005e6838113004a3a441bc801705720aec17986f51d56009c062809d0a6e1654262842501fe363a00bc005002e0094180836106ee0de474880611c1a2f74159802f036201ec02482350076018a017c005002e009474880611c1a0c04045837706f222a2012c005002e215438d80ed004a02340ee90ad01dd00960028855002e25b415d84830bd60d642cb8925000e04a200bc3b300be005c03480ef00ea001c037806d04a9005e179901a801301440964005800a341c0898009023204b42b880da800b02643058017000a040c00482b5057601dc17882f305c23af4012802f090603b42f68359022e13b2017c7bf005e031c01c40258132005c09685230c1600140818009056a0aec03b82f105c20094241802f01fe005c00281030132182c0968523004a002415a82f1090614242168ebd03e617245ff8321064a0d0408340258202020418080bb01c2187c059402188fe0112004c00506ca00240108e1d01ed00861208025025a0084028c5a1018500962ed807d0166034431681dd009d00866838113025a14841208081096500367f080b280130d9400282410132005c07a8103001a00240d48f8c801300840538008804300941b0400d825a2b9c040800d02460082012c017060e0952004c0e7002e001408180f501020d840c880ff01f2135c3ae80b2800b00140048025014a170c8459073014e17340974025804a014400b9073000a30740ef80dd005101460128099002e04b42cd8ae7000a039c306808106ca0ad41708050805f2b9c040836506020d8430b8df1032219ec05882650391009601283b520e600bc08680d906f20174038402f804a0ed4839840d001201942f685e70bd60c0418480c10b26209c38d83d105be3e1c1a4802e80cb0ed40028775010e0d82012c00500120a5c012812d002e0ebc7b38c0f1c3a047484980650ce20c544a681470a1e112426480ff0241009602280250132341c2b7811280bf043403480d8804b0d942c2802480a337c40684025800a039c04b80990c16005c01f812d15b2166c39386f915b2096c010cb190eda0082006c0eb1dea03a2004c1f900121c3401281f900120bcc006820b06ca42ac0528051025a2b6406f809901ea00f42cd805e804b07e400482f3001a0b841b290ab004a01461808e91013a19541b08595034a1c42012c0a5025a026407a803d0b36020405080d0801b0b5c004c1f90012035c00481f9015241c40048025025a00341be908b056a090447482670caa044c081803d0166020402840098572026c1bb800900fe41c401281f9010601840448229007a05f40c080e500e6025402240e58ff20f0a04dc349001101fe0fc809a804b07e401280a50135009600481f901520394114822702e605a41309071001a02141c0837d0a32189c2b482db21260c940e78025049a0424000856307ce03fc6c78112801307e4004807f0151035e3b0838081533c7c2e7407f83f201fc04dc09b044d01ce1a9807280ff04140fc807f0452026e06b82b880ff41c4398885501520024838821f0e622154180812f013201fc04d8c4f01ce03fc6e7840f0185026e83886e50b9d01fe04d807e825f01bc0298b90820b0294097400983f203941138009014a0414097c96d056a073c7c6410583f203941138009014a)) (q (ReplayFast.packedGroup 4 0x1d8c036802d01660034017840b090200da009c017001602fc068836906d603f409685f3000e030c2d084f706fe1c0c00080bd01e2001410b821902560164093876300da00b4059800d081600da005c01701fa034409685f3017e001c06185a109ee0dfc38186170d7a000405e81d501e20014005812b00b2049c3b1806d005a1b8c059804100d211746ce840b045a028477a8f5f00760654067400b81a204b42f98da2800b001409640098be61cdc38c8d2900961e542598c9701a614943284007825a00041d9800580ca036a000c0b3000a02dc040800115ce183c3a986fb1c8602f2002c005005202fa002c001016e00d40564001800200142d280d4800b001c0614001800e002c00280990206167407980010036006416e40058026001c0048241000a185405982fb061a1ac437d80bd016e046c8084005800a007483885c9071100267368008800b02b400580070186001c2d0812d010a001400a8569069a0d2407d80c88017000c05f8007018602dc2d0859d025a0264059800b11e602b2003c023004e001c096859b0132185405982fb016e14c469380ad02160454044804d02562b4c1694027800e04b42d1801301a9008e003812d0b460352009c003017d001e1308007016602f405b80ad023602d405f4007800e02642cf800301a9) (q (ReplayFast.packedGroup 3 0x2002c0010012035400180bf000a02b405e8025025a17cc00380c30b4203f41bf870319da0044068897b05c21d4c3758679001601dc15c400b87c2003c2204009800a013c05680070186000414b807900121834048802b178e2f2403681730449002614b801f000a013c0568025025a001c06185a101e203442f987531dea19e437580cb011e11f4004400581a2005c05f80fd025a001c06185a101e217cc27b832d0c2e1b2438786b300160dac1b48013071e00147ef806708fa02cc6098a47008500160098017001602fc068836906d603f409685f3000e030c2d084f706fe1c0c00080bd01e200140958059024e) (ReplayFast.packedGroup 2 0xa000414a800500020edc002800100060ee40614003804a001c0028021000602b402780bf0a3e1c3c05986ab050a3aec04c82411cd9001e06880070016024400680b30186002406a804f015a17dc010807900aa34da006c001076e0012005c001052a0012004c0d50b4a030a003c0050772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30951 : (runProg 6 (evenMask 217) (s30951,get4 s30951 0) p30951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h52 h63 h64 h66 h84 h85 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u116 := (R u52 Z2666 52)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have good : Claims4 f s30951 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4272 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R (R (R Z5192 u63 63) u84 84) u124 124) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1857 98),Z6743,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u57 Z3032 57)⟩,⟨⟨Z271,Z4567,Z271,Z271⟩,⟨(R u52 Z980 52),(R Z5365 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u48 Z2045 48),Z6896,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3495⟩,⟨⟨(R u65 Z427 65),(R (R Z4882 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,(R Z7167 u44 44),Z2401,Z2401⟩,Z3722⟩,⟨⟨Z591,(R Z5045 u124 124),Z591,Z591⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5777 u124 124),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R u52 Z2687 52) u56 56),(R (R Z7593 u28 28) u44 44),(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z805 u96 96),(R Z5222 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1905,Z6786,Z1905,Z1905⟩,Z3322⟩,⟨⟨(R u71 Z318 71),(R (R Z4646 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1086,(R Z5403 u90 90),Z1086,Z1086⟩,⟨(R u121 Z2117 121),Z6940,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3546⟩,⟨⟨Z467,(R (R Z4919 u84 84) u124 124),Z467,Z467⟩,⟨Z1372,(R (R Z5641 u96 96) u124 124),Z1372,Z1372⟩,⟨(R u57 Z2509 57),(R Z7287 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3795⟩,⟨⟨Z628,(R (R Z5078 u84 84) u90 90),Z628,Z628⟩,⟨(R u65 Z1701 65),(R Z5826 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2789 62),(R (R Z7649 u28 28) u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4391,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R Z5275 u124 124),Z864,Z864⟩,⟨(R Z1949 u34 34),(R Z6829 u28 28),(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z3373⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4732 u63 63) u124 124) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5449,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u44 44),Z7017,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3610⟩,⟨⟨Z518,(R Z4957 u107 107),Z518,Z518⟩,⟨Z1391,Z5698,Z1391,Z1391⟩,⟨(R u98 Z2596 98),Z7416,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3858⟩,⟨⟨Z657,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z657,Z657⟩,⟨(R u98 (R Z1763 u66 66) 98),Z5971,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨(R u120 Z2858 120),(R (R Z7737 u28 28) u44 44),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4482,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z941,(R (R Z5318 u90 90) u107 107),Z941,Z941⟩,⟨(R u7 Z1996 7),Z6869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3425⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,(R (R Z5505 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2336,(R Z7072 u28 28),Z2336,Z2336⟩,Z3663⟩,⟨⟨Z573,Z5006,Z573,Z573⟩,⟨(R (R (R Z1498 u85 85) u94 94) u125 125),Z5739,(R (R (R Z1498 u85 85) u94 94) u125 125),(R (R (R Z1498 u85 85) u94 94) u125 125)⟩,⟨(R Z2660 u116 116),(R Z7491 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3899⟩,⟨⟨(R u7 Z707 7),(R Z5153 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1814,Z6716,Z1814,Z1814⟩,⟨(R u57 Z2948 57),(R Z7823 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4278 u90 90) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z754,(R Z5197 u90 90),Z754,Z754⟩,⟨Z1871,Z6751,Z1871,Z1871⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z293,(R (R Z4586 u63 63) u127 127),Z293,Z293⟩,⟨(R u52 Z989 52),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u120 Z2062 120),Z6910,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3503⟩,⟨⟨Z436,(R (R (R Z4903 u63 63) u124 124) u127 127),Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5598 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7216,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3739⟩,⟨⟨Z595,(R (R Z5053 u63 63) u127 127),Z595,Z595⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5784 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z7612,Z2735,Z2735⟩,Z4055⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4322,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5246 u63 63) u96 96) u127 127),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1919,Z6790,Z1919,Z1919⟩,Z3328⟩,⟨⟨(R u71 Z322 71),(R Z4686 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1095,(R (R Z5413 u90 90) u124 124),Z1095,Z1095⟩,⟨(R Z2131 u107 107),Z6960,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3563⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4935 u124 124),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1376,(R (R (R (R Z5652 u63 63) u96 96) u124 124) u127 127),Z1376,Z1376⟩,⟨(R u121 Z2535 121),Z7300,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3818⟩,⟨⟨Z635,(R Z5090 u84 84),Z635,Z635⟩,⟨(R u98 Z1740 98),(R (R Z5834 u63 63) u127 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2825,(R (R Z7682 u44 44) u85 85),Z2825,Z2825⟩,Z4099⟩⟩,⟨⟨⟨Z156,(R (R Z4418 u63 63) u127 127),Z156,Z156⟩,⟨Z879,Z5288,Z879,Z879⟩,⟨(R u98 Z1957 98),(R Z6835 u44 44),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3380⟩,⟨⟨(R u7 Z339 7),Z4741,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5460,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z7043 u28 28),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3615⟩,⟨⟨Z525,(R (R Z4978 u63 63) u127 127),Z525,Z525⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R Z5707 u63 63) u124 124) u127 127),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u52 Z2619 52),Z7437,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3863⟩,⟨⟨(R Z677 u30 30),(R Z5133 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1770,(R Z6063 u28 28),Z1770,Z1770⟩,⟨(R u128 (R u120 Z2913 120) 128),(R (R Z7750 u28 28) u44 44),(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4506 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,(R (R (R Z5339 u63 63) u90 90) u127 127),Z958,Z958⟩,⟨(R u71 Z2012 71),(R Z6878 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3441⟩,⟨⟨Z386,(R Z4828 u96 96),Z386,Z386⟩,⟨Z1196,(R (R Z5531 u63 63) u127 127),Z1196,Z1196⟩,⟨(R (R Z2345 u110 110) u125 125),Z7077,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3675⟩,⟨⟨Z578,Z5015,Z578,Z578⟩,⟨Z1555,(R Z5748 u124 124),Z1555,Z1555⟩,⟨(R Z2664 u116 116),(R (R Z7527 u28 28) u44 44),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3976⟩,⟨⟨(R u7 Z716 7),(R (R Z5160 u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z6725,Z1818,Z1818⟩,⟨(R u121 Z2961 121),(R Z7837 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4290 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 Z773 48),(R Z5204 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1893,(R Z6760 u44 44),Z1893,Z1893⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z298 u66 66),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1044,(R (R Z5380 u90 90) u124 124),Z1044,Z1044⟩,⟨(R u120 Z2075 120),Z6925,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3519⟩,⟨⟨Z452,(R Z4907 u84 84),Z452,Z452⟩,⟨(R Z1312 u28 28),(R Z5609 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7250 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3760⟩,⟨⟨Z599,(R Z5059 u84 84),Z599,Z599⟩,⟨Z1659,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨(R (R Z2766 u118 118) u125 125),Z7622,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4063⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4339,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),Z5258,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1923,(R Z6808 u28 28),Z1923,Z1923⟩,Z3341⟩,⟨⟨(R u71 Z327 71),(R Z4702 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1102 u30 30),Z5425,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6976 u85 85),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3569⟩,⟨⟨Z493,(R Z4942 u90 90),Z493,Z493⟩,⟨Z1381,Z5667,Z1381,Z1381⟩,⟨(R u121 Z2544 121),(R Z7322 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3824⟩,⟨⟨Z644,(R Z5097 u84 84),Z644,Z644⟩,⟨(R u98 Z1746 98),(R (R Z5856 u63 63) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2848 u56 56),(R (R Z7693 u28 28) u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4108⟩⟩,⟨⟨⟨Z162,(R (R Z4434 u96 96) u107 107),Z162,Z162⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5301 u124 124),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6842 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3386⟩,⟨⟨(R u7 Z343 7),(R (R Z4750 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z7059,Z2295,Z2295⟩,Z3620⟩,⟨⟨(R Z543 u107 107),(R (R Z4989 u96 96) u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1461,(R Z5715 u124 124),Z1461,Z1461⟩,⟨Z2632,(R Z7448 u28 28),Z2632,Z2632⟩,Z3873⟩,⟨⟨Z683,(R Z5138 u84 84),Z683,Z683⟩,⟨Z1789,Z6159,Z1789,Z1789⟩,⟨(R u57 Z2938 57),(R (R Z7759 u28 28) u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5350 u90 90) u96 96) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z6887,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3447⟩,⟨⟨(R u1 Z395 1),(R (R Z4848 u63 63) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u120 Z1212 120),(R (R Z5541 u63 63) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2354 62),(R Z7097 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3691⟩,⟨⟨Z582,(R (R Z5020 u63 63) u127 127),Z582,Z582⟩,⟨Z1574,(R Z5756 u107 107),Z1574,Z1574⟩,⟨(R u52 Z2670 52),Z7579,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z4002⟩,⟨⟨(R u7 Z723 7),(R Z5179 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1837 52),Z6731,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4298 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 Z778 48),Z5216,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1899,Z6780,Z1899,Z1899⟩,Z3317⟩,⟨⟨(R u7 Z314 7),Z4632,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z6934 u85 85),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3525⟩,⟨⟨Z458,(R Z4911 u84 84),Z458,Z458⟩,⟨(R Z1363 u28 28),(R (R (R Z5616 u63 63) u96 96) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u48 (R Z2477 u44 44) 48) u64 64),Z7262,(R (R u48 (R Z2477 u44 44) 48) u64 64),(R (R u48 (R Z2477 u44 44) 48) u64 64)⟩,Z3780⟩,⟨⟨Z620,(R (R Z5071 u84 84) u124 124),Z620,Z620⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5809 u107 107) u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2771 u85 85) u125 125),(R Z7636 u85 85),(R (R Z2771 u85 85) u125 125),(R (R Z2771 u85 85) u125 125)⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4379,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),(R Z5266 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1933,(R Z6814 u44 44),Z1933,Z1933⟩,Z3355⟩,⟨⟨(R u71 Z331 71),(R (R Z4720 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R Z5434 u96 96) u107 107),(R (R (R Z1126 u85 85) u94 94) u118 118),(R (R (R Z1126 u85 85) u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z6997 u28 28) u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3591⟩,⟨⟨Z506,(R (R Z4950 u90 90) u124 124),Z506,Z506⟩,⟨Z1387,(R (R Z5686 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u121 Z2551 121),(R Z7392 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3835⟩,⟨⟨Z651,(R (R Z5113 u84 84) u124 124),Z651,Z651⟩,⟨(R u98 Z1755 98),(R Z5864 u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u120 Z2852 120),(R Z7723 u44 44),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R (R Z4467 u63 63) u96 96) u127 127),Z166,Z166⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5309 u63 63) u127 127),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3413⟩,⟨⟨(R u71 Z363 71),(R Z4768 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R (R Z5487 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2319,(R Z7064 u44 44),Z2319,Z2319⟩,Z3647⟩,⟨⟨Z547,(R Z5000 u124 124),Z547,Z547⟩,⟨Z1485,Z5728,Z1485,Z1485⟩,⟨Z2656,(R Z7470 u44 44),Z2656,Z2656⟩,Z3877⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1794,(R (R Z6555 u28 28) u44 44),Z1794,Z1794⟩,⟨(R u57 Z2943 57),Z7777,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨Z267,Z4531,Z267,Z267⟩,⟨Z973,(R (R Z5361 u90 90) u124 124),Z973,Z973⟩,⟨Z2024,(R Z6891 u28 28),Z2024,Z2024⟩,Z3456⟩,⟨⟨(R u65 Z418 65),Z4863,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7153,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3710⟩,⟨⟨Z587,Z5030,Z587,Z587⟩,⟨Z1591,Z5762,Z1591,Z1591⟩,⟨(R u52 Z2680 52),(R Z7588 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z4012⟩,⟨⟨(R u71 Z739 71),(R (R Z5185 u84 84) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1849,Z6737,Z1849,Z1849⟩,Z3018,(R (R Z4264 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4274 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z5193 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1859 98),(R Z6744 u44 44),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u57 Z3034 57)⟩,⟨⟨Z287,Z4568,Z287,Z287⟩,⟨Z982,(R Z5367 u90 90),Z982,Z982⟩,⟨(R Z2053 u56 56),(R Z6897 u44 44),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R (R Z4893 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2402 48),(R Z7192 u28 28),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3733⟩,⟨⟨Z592,(R (R Z5046 u63 63) u127 127),Z592,Z592⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5778 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R u52 Z2689 52) u56 56),(R Z7594 u28 28),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z806 u112 112),(R (R Z5234 u63 63) u127 127),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1908,Z6787,Z1908,Z1908⟩,Z3323⟩,⟨⟨(R u71 Z319 71),Z4674,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5406 u90 90) u124 124),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6941,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3547⟩,⟨⟨Z470,(R (R (R Z4920 u63 63) u84 84) u127 127),Z470,Z470⟩,⟨Z1373,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1373,Z1373⟩,⟨(R u57 Z2512 57),(R Z7295 u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3801⟩,⟨⟨Z629,(R (R (R Z5086 u84 84) u90 90) u124 124),Z629,Z629⟩,⟨(R u65 Z1703 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),(R Z7668 u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4399,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,(R (R Z5276 u63 63) u127 127),Z869,Z869⟩,⟨(R Z1950 u34 34),Z6832,(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3375⟩,⟨⟨(R u7 Z336 7),(R Z4733 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u44 44),(R Z7018 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3611⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨Z1392,(R Z5700 u124 124),Z1392,Z1392⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7420,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3859⟩,⟨⟨Z663,(R Z5127 u84 84),Z663,Z663⟩,⟨(R u98 (R Z1764 u66 66) 98),Z6029,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨Z2863,(R Z7738 u28 28),Z2863,Z2863⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4484,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z942,(R Z5319 u90 90),Z942,Z942⟩,⟨(R u7 Z1997 7),(R Z6870 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3427⟩,⟨⟨(R u71 Z368 71),(R (R Z4812 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,(R (R (R Z5508 u63 63) u124 124) u127 127),Z1184,Z1184⟩,⟨Z2339,Z7073,Z2339,Z2339⟩,Z3666⟩,⟨⟨Z574,(R Z5010 u124 124),Z574,Z574⟩,⟨(R (R Z1499 u85 85) u125 125),(R Z5741 u124 124),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R Z2661 u116 116),Z7496,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3919⟩,⟨⟨(R u7 Z710 7),(R (R Z5155 u84 84) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1815 u107 107),Z6718,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2955 121),Z7826,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4282 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,(R (R Z5199 u90 90) u107 107),Z758,Z758⟩,⟨Z1873,Z6753,Z1873,Z1873⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z294 u66 66),(R (R Z4587 u63 63) u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1024,(R (R Z5373 u90 90) u107 107),Z1024,Z1024⟩,⟨(R u120 Z2068 120),(R Z6920 u85 85),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3505⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨Z1296,(R Z5602 u96 96),Z1296,Z1296⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7217 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3756⟩,⟨⟨Z596,(R (R (R Z5056 u63 63) u124 124) u127 127),Z596,Z596⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5785 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z7613,Z2740,Z2740⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z810 u96 96) u112 112),Z5253,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1920,Z6792,Z1920,Z1920⟩,Z3331⟩,⟨⟨(R u71 Z324 71),(R (R Z4690 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5414 u63 63) u90 90) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2136,(R Z6961 u28 28),Z2136,Z2136⟩,Z3564⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4936 u63 63) u127 127),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1377,Z5658,Z1377,Z1377⟩,⟨(R u121 Z2538 121),Z7301,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3820⟩,⟨⟨Z637,(R Z5091 u84 84),Z637,Z637⟩,⟨(R u98 Z1741 98),(R (R (R Z5837 u63 63) u124 124) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2838,(R Z7688 u28 28),Z2838,Z2838⟩,Z4100⟩⟩,⟨⟨⟨Z158,(R (R Z4419 u63 63) u127 127),Z158,Z158⟩,⟨Z882,(R Z5290 u124 124),Z882,Z882⟩,⟨(R u98 Z1963 98),Z6836,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3382⟩,⟨⟨(R u7 Z340 7),Z4743,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7049 u44 44),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3616⟩,⟨⟨Z531,(R Z4979 u96 96),Z531,Z531⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5711,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u52 Z2620 52),(R Z7444 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3864⟩,⟨⟨(R Z678 u30 30),(R Z5134 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1773,(R Z6087 u44 44),Z1773,Z1773⟩,⟨(R u120 Z2914 120),(R Z7753 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,(R (R Z5341 u90 90) u96 96),Z961,Z961⟩,⟨(R u71 Z2013 71),Z6884,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3443⟩,⟨⟨Z387,(R (R Z4836 u96 96) u124 124),Z387,Z387⟩,⟨Z1203,Z5532,Z1203,Z1203⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7078 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3677⟩,⟨⟨Z579,Z5016,Z579,Z579⟩,⟨Z1556,(R (R Z5749 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2665,Z7547,Z2665,Z2665⟩,(R Z3978 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1824 52),Z6726,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u121 Z2962 121),(R Z7843 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4291 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u48 Z774 48),(R (R Z5206 u90 90) u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1894,Z6764,Z1894,Z1894⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z304 7),Z4626,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1046,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1046,Z1046⟩,⟨(R Z2078 u112 112),Z6926,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3521⟩,⟨⟨Z453,(R (R Z4908 u84 84) u96 96),Z453,Z453⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5611 u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7251 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3762⟩,⟨⟨Z609,(R (R Z5060 u84 84) u96 96),Z609,Z609⟩,⟨(R u1 Z1672 1),(R Z5802 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R Z7623 u44 44),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,Z4067⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4347,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z5260,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6809,Z1924,Z1924⟩,Z3351⟩,⟨⟨(R u71 Z328 71),(R (R Z4706 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1114,(R (R Z5430 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u98 Z2164 98),Z6985,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3570⟩,⟨⟨Z499,(R Z4944 u90 90),Z499,Z499⟩,⟨Z1384,(R Z5670 u124 124),Z1384,Z1384⟩,⟨(R u121 Z2547 121),(R Z7353 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3825⟩,⟨⟨Z646,(R Z5098 u84 84),Z646,Z646⟩,⟨(R u98 Z1749 98),(R Z5858 u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7694 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4446 u96 96),Z163,Z163⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5302 u63 63) u127 127),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u7 Z1984 7),(R Z6843 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3388⟩,⟨⟨(R u7 Z344 7),(R Z4753 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5473 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z7061,Z2310,Z2310⟩,Z3642⟩,⟨⟨(R Z544 u107 107),(R (R (R Z4990 u63 63) u96 96) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5716 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2651,(R (R Z7449 u28 28) u44 44),Z2651,Z2651⟩,Z3874⟩,⟨⟨Z689,(R Z5142 u84 84),Z689,Z689⟩,⟨Z1790,(R Z6363 u28 28),Z1790,Z1790⟩,⟨(R u57 Z2939 57),(R (R Z7763 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4519 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2021 71),Z6888,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3449⟩,⟨⟨(R u1 Z396 1),(R (R Z4858 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1224 120),Z5546,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2356 62),(R Z7128 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3696⟩,⟨⟨Z584,(R Z5021 u107 107),Z584,Z584⟩,⟨(R Z1578 u63 63),(R Z5757 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u52 Z2674 52),Z7581,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z4004⟩,⟨⟨(R u7 Z725 7),(R (R Z5181 u84 84) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1845 98),Z6732,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4300 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z779,Z5218,Z779,Z779⟩,⟨Z1900,(R Z6781 u85 85),Z1900,Z1900⟩,Z3318⟩,⟨⟨(R u7 Z315 7),Z4636,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z5393 u90 90),Z1079,Z1079⟩,⟨(R u57 Z2095 57),(R Z6936 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3528⟩,⟨⟨Z459,(R Z4915 u84 84),Z459,Z459⟩,⟨Z1368,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1368,Z1368⟩,⟨(R (R u48 Z2478 48) u64 64),Z7273,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3782⟩,⟨⟨Z621,(R (R (R Z5072 u63 63) u84 84) u127 127),Z621,Z621⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u62 Z2777 62),(R (R Z7643 u28 28) u85 85),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5267 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1934,Z6815,Z1934,Z1934⟩,Z3357⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4729 u63 63) u124 124) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1127 u85 85) u94 94) u118 118),(R Z5435 u96 96),(R (R (R Z1127 u85 85) u94 94) u118 118),(R (R (R Z1127 u85 85) u94 94) u118 118)⟩,⟨Z2204,Z7002,Z2204,Z2204⟩,Z3593⟩,⟨⟨Z512,(R (R (R Z4951 u63 63) u90 90) u127 127),Z512,Z512⟩,⟨Z1388,Z5693,Z1388,Z1388⟩,⟨Z2560,Z7404,Z2560,Z2560⟩,Z3837⟩,⟨⟨Z652,(R (R (R Z5114 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5865 u63 63) u127 127),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R u120 Z2854 120),(R Z7734 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z185,Z4470,Z185,Z185⟩,⟨Z928,(R (R (R Z5312 u63 63) u124 124) u127 127),Z928,Z928⟩,⟨(R u7 Z1992 7),Z6864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3415⟩,⟨⟨(R u71 Z364 71),(R Z4787 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5495,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2320,Z7067,Z2320,Z2320⟩,Z3649⟩,⟨⟨Z548,(R (R Z5001 u63 63) u127 127),Z548,Z548⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),(R Z5730 u124 124),(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2657,Z7471,Z2657,Z2657⟩,Z3878⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5148 u84 84) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1797,Z6713,Z1797,Z1797⟩,⟨(R u57 Z2944 57),(R Z7791 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z268,(R Z4548 u124 124),Z268,Z268⟩,⟨(R u52 Z974 52),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2030,Z6892,Z2030,Z2030⟩,Z3458⟩,⟨⟨(R u65 Z421 65),(R Z4866 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5565 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2365 62),(R Z7154 u44 44),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3713⟩,⟨⟨Z588,(R Z5034 u124 124),Z588,Z588⟩,⟨(R Z1600 u96 96),(R Z5766 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u52 Z2681 52),(R Z7590 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1851,(R Z6738 u28 28),Z1851,Z1851⟩,(R u57 Z3020 57),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4275 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z5195 u90 90) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1862,Z6745,Z1862,Z1862⟩,(R u121 Z3059 121)⟩,⟨⟨Z288,Z4572,Z288,Z288⟩,⟨(R u52 Z983 52),(R Z5369 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2057,Z6898,Z2057,Z2057⟩,Z3500⟩,⟨⟨(R u65 Z430 65),(R (R Z4897 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5596 u96 96) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2408 48),Z7195,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3735⟩,⟨⟨Z593,(R (R Z5050 u63 63) u127 127),Z593,Z593⟩,⟨(R Z1605 u127 127),(R Z5781 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2719,(R Z7596 u28 28),Z2719,Z2719⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4315,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5241 u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1911,Z6788,Z1911,Z1911⟩,Z3325⟩,⟨⟨(R u71 Z320 71),Z4676,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1089,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1089,Z1089⟩,⟨(R u121 Z2126 121),(R Z6942 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3548⟩,⟨⟨Z473,(R Z4921 u90 90),Z473,Z473⟩,⟨Z1374,(R (R (R Z5646 u63 63) u96 96) u127 127),Z1374,Z1374⟩,⟨(R u57 Z2516 57),(R Z7297 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3806⟩,⟨⟨Z631,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z631,Z631⟩,⟨(R u65 Z1704 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2792 62),(R (R Z7669 u44 44) u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4407,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,(R (R Z5283 u107 107) u124 124),Z875,Z875⟩,⟨(R u98 Z1951 98),Z6833,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3376⟩,⟨⟨(R u7 Z337 7),(R Z4738 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5454,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2213 u44 44),Z7021,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3613⟩,⟨⟨Z520,Z4962,Z520,Z520⟩,⟨Z1393,(R (R Z5701 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2613,(R Z7427 u85 85),Z2613,Z2613⟩,Z3860⟩,⟨⟨(R Z675 u30 30),(R Z5130 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1765,Z6031,Z1765,Z1765⟩,⟨(R Z2877 u127 127),(R Z7740 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4494,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z943,(R Z5321 u90 90),Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z6874 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3428⟩,⟨⟨(R u71 Z369 71),Z4821,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,(R Z5509 u96 96),Z1193,Z1193⟩,⟨(R (R Z2342 u110 110) u125 125),Z7075,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3670⟩,⟨⟨Z576,(R (R Z5011 u63 63) u127 127),Z576,Z576⟩,⟨Z1553,(R (R Z5742 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2662 u116 116),(R Z7512 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1816 u107 107),Z6720,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2956 121),(R Z7827 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4283 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z770,(R Z5200 u90 90),Z770,Z770⟩,⟨Z1877,(R Z6754 u28 28),Z1877,Z1877⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z295 u66 66),(R (R Z4588 u63 63) u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1032,(R Z5374 u90 90),Z1032,Z1032⟩,⟨Z2069,(R Z6922 u28 28),Z2069,Z2069⟩,Z3506⟩,⟨⟨Z447,(R (R Z4905 u84 84) u90 90),Z447,Z447⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5606 u96 96) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7220,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3758⟩,⟨⟨Z597,(R (R Z5057 u84 84) u90 90),Z597,Z597⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5788 u63 63) u124 124) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2744,(R Z7614 u44 44),Z2744,Z2744⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4331,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R Z5256 u124 124),Z811,Z811⟩,⟨Z1921,(R Z6796 u28 28),Z1921,Z1921⟩,Z3333⟩,⟨⟨(R u71 Z325 71),(R (R Z4691 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5417 u63 63) u90 90) u124 124) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2157 u34 34) u44 44),Z6962,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,Z3566⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4937 u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1378,(R Z5661 u124 124),Z1378,Z1378⟩,⟨(R u121 Z2541 121),Z7302,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821⟩,⟨⟨Z638,(R Z5092 u84 84),Z638,Z638⟩,⟨(R u98 Z1743 98),Z5853,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2846 u56 56) u63 63),(R Z7690 u28 28),(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩,Z4102⟩⟩,⟨⟨⟨Z159,(R Z4422 u96 96),Z159,Z159⟩,⟨Z887,(R (R Z5291 u63 63) u127 127),Z887,Z887⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6839 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3384⟩,⟨⟨(R u7 Z341 7),Z4746,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5467,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z7053,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3618⟩,⟨⟨Z540,(R Z4980 u96 96),Z540,Z540⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z5712,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u52 Z2623 52),(R Z7446 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3866⟩,⟨⟨Z679,(R (R Z5136 u84 84) u124 124),Z679,Z679⟩,⟨Z1787,Z6111,Z1787,Z1787⟩,⟨(R u128 (R u120 Z2924 120) 128),(R (R Z7755 u28 28) u44 44),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4512 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z964 u84 84),(R (R Z5342 u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z6885,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4837 u63 63) u96 96) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u56 56),Z5534,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2347 u125 125),Z7081,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3689⟩,⟨⟨Z580,Z5017,Z580,Z580⟩,⟨Z1558,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1558,Z1558⟩,⟨(R u52 Z2668 52),(R (R Z7568 u28 28) u85 85),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1825,(R Z6727 u44 44),Z1825,Z1825⟩,(R u121 Z2963 121),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4292 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 Z776 48),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1897,(R Z6769 u28 28),Z1897,Z1897⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z305 7),Z4627,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1049,(R (R Z5382 u90 90) u107 107),Z1049,Z1049⟩,⟨Z2083,Z6927,Z2083,Z2083⟩,Z3522⟩,⟨⟨Z456,(R Z4909 u84 84),Z456,Z456⟩,⟨Z1341,(R Z5613 u96 96),Z1341,Z1341⟩,⟨(R u48 Z2463 48),(R (R Z7253 u28 28) u44 44),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3763⟩,⟨⟨Z615,(R Z5067 u84 84),Z615,Z615⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5805 u107 107) u124 124),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z7626,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,Z4074⟩⟩,⟨⟨⟨Z88,(R (R Z4366 u63 63) u127 127),Z88,Z88⟩,⟨(R u65 Z840 65),Z5262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1927,Z6811,Z1927,Z1927⟩,Z3352⟩,⟨⟨(R u71 Z329 71),(R (R Z4707 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1124 u85 85) u94 94) u118 118),(R Z5431 u96 96),(R (R (R Z1124 u85 85) u94 94) u118 118),(R (R (R Z1124 u85 85) u94 94) u118 118)⟩,⟨(R u98 Z2171 98),(R Z6992 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3572⟩,⟨⟨Z500,(R Z4946 u90 90),Z500,Z500⟩,⟨Z1385,(R (R Z5671 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u121 Z2548 121),(R (R Z7358 u28 28) u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3830⟩,⟨⟨Z647,(R (R (R Z5101 u63 63) u84 84) u127 127),Z647,Z647⟩,⟨(R u98 Z1750 98),(R (R Z5859 u63 63) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7713,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z4462 u96 96) u124 124),Z164,Z164⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5306 u63 63) u127 127),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z6844 u28 28) u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3390⟩,⟨⟨(R u71 Z361 71),(R Z4754 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2316,Z7062,Z2316,Z2316⟩,Z3644⟩,⟨⟨(R Z545 u107 107),Z4992,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1470 u30 30),(R (R Z5723 u107 107) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2652,(R Z7450 u28 28),Z2652,Z2652⟩,Z3875⟩,⟨⟨(R Z700 u110 110),(R Z5143 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1791,(R Z6409 u28 28),Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R (R Z7765 u28 28) u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4523,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z5352 u90 90),Z969,Z969⟩,⟨(R u71 Z2022 71),(R Z6889 u85 85),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3452⟩,⟨⟨(R u1 Z398 1),(R Z4859 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5549 u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7130 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3707⟩,⟨⟨Z585,(R (R Z5027 u107 107) u124 124),Z585,Z585⟩,⟨(R Z1579 u63 63),(R (R Z5759 u107 107) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u52 Z2675 52),Z7583,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z4008⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1846 98),Z6733,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4306 u90 90) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z785,(R Z5220 u124 124),Z785,Z785⟩,⟨Z1902,Z6782,Z1902,Z1902⟩,Z3319⟩,⟨⟨(R u7 Z316 7),(R Z4642 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R (R Z5395 u90 90) u124 124),Z1082,Z1082⟩,⟨(R u57 Z2099 57),Z6937,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3531⟩,⟨⟨Z461,(R Z4916 u84 84),Z461,Z461⟩,⟨Z1369,(R (R (R (R Z5624 u63 63) u96 96) u107 107) u127 127),Z1369,Z1369⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z7274 u44 44),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,Z3793⟩,⟨⟨Z625,(R (R Z5073 u84 84) u90 90),Z625,Z625⟩,⟨(R u65 Z1698 65),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2780 62),(R (R Z7645 u28 28) u85 85),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4383,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1940,(R (R Z6819 u28 28) u85 85),Z1940,Z1940⟩,Z3359⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4730 u63 63) u124 124) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R Z5442 u63 63) u96 96) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2207,Z7004,Z2207,Z2207⟩,Z3596⟩,⟨⟨Z514,Z4955,Z514,Z514⟩,⟨Z1389,(R Z5696 u124 124),Z1389,Z1389⟩,⟨(R u52 Z2573 52),Z7412,(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3840⟩,⟨⟨Z653,(R (R Z5122 u84 84) u96 96),Z653,Z653⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R (R Z5868 u63 63) u124 124) u127 127),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R u120 Z2855 120),(R Z7735 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4474,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z938,(R Z5315 u90 90),Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z6865 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3422⟩,⟨⟨(R u71 Z365 71),(R Z4794 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2332,Z7068,Z2332,Z2332⟩,Z3651⟩,⟨⟨Z551,Z5002,Z551,Z551⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5731 u63 63) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2658,(R Z7479 u44 44),Z2658,Z2658⟩,Z3879⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5151 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1803,Z6714,Z1803,Z1803⟩,⟨(R u57 Z2946 57),(R Z7819 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R Z4552 u63 63) u127 127),Z269,Z269⟩,⟨Z976,(R Z5363 u90 90),Z976,Z976⟩,⟨(R u48 Z2032 48),Z6894,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3469⟩,⟨⟨(R u65 Z422 65),(R (R Z4867 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R (R Z5576 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2367 62),Z7155,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3715⟩,⟨⟨Z589,(R (R Z5035 u63 63) u127 127),Z589,Z589⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5767 u63 63) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u52 Z2682 52),(R Z7591 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z4020⟩,⟨⟨(R u71 Z742 71),(R (R Z5188 u84 84) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1853,Z6741,Z1853,Z1853⟩,(R u57 Z3021 57),(R Z4270 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4276 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R Z5196 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1869 u116 116),Z6749,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z289,Z4576,Z289,Z289⟩,⟨(R u52 Z986 52),(R (R Z5371 u90 90) u124 124),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u120 Z2059 120),Z6900,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R (R Z4900 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2412,(R Z7198 u44 44),Z2412,Z2412⟩,Z3737⟩,⟨⟨Z594,(R Z5052 u124 124),Z594,Z594⟩,⟨Z1614,(R (R Z5782 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2729,Z7602,Z2729,Z2729⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4318 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z5245 u96 96) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1914,(R Z6789 u44 44),Z1914,Z1914⟩,Z3326⟩,⟨⟨(R u71 Z321 71),Z4680,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1092,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1092,Z1092⟩,⟨(R u121 Z2128 121),(R Z6955 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3550⟩,⟨⟨Z479,Z4931,Z479,Z479⟩,⟨Z1375,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1375,Z1375⟩,⟨(R u57 Z2518 57),Z7298,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3817⟩,⟨⟨Z632,(R Z5088 u84 84),Z632,Z632⟩,⟨(R u98 Z1739 98),(R Z5833 u124 124),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2795 u56 56),(R (R Z7674 u44 44) u85 85),(R Z2795 u56 56),(R Z2795 u56 56)⟩,Z4092⟩⟩,⟨⟨⟨Z141,Z4408,Z141,Z141⟩,⟨Z877,(R (R (R Z5284 u63 63) u107 107) u127 127),Z877,Z877⟩,⟨Z1954,Z6834,Z1954,Z1954⟩,Z3378⟩,⟨⟨(R u7 Z338 7),Z4739,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z5456,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2283,(R Z7031 u44 44),Z2283,Z2283⟩,Z3614⟩,⟨⟨Z522,(R (R Z4965 u63 63) u127 127),Z522,Z522⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5704 u63 63) u127 127),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u52 Z2616 52),(R Z7434 u28 28),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3861⟩,⟨⟨(R Z676 u30 30),(R Z5132 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1767,Z6043,Z1767,Z1767⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z7749 u28 28),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z194,Z4498,Z194,Z194⟩,⟨Z956,(R (R (R Z5326 u63 63) u90 90) u127 127),Z956,Z956⟩,⟨(R u71 Z2010 71),Z6875,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3430⟩,⟨⟨(R u71 Z370 71),(R (R Z4825 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1194,(R (R (R Z5520 u63 63) u96 96) u127 127),Z1194,Z1194⟩,⟨(R (R Z2344 u110 110) u125 125),Z7076,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3672⟩,⟨⟨Z577,Z5013,Z577,Z577⟩,⟨Z1554,(R (R Z5746 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2663 u116 116),(R Z7522 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3974⟩,⟨⟨(R u7 Z714 7),(R (R Z5159 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u107 107),(R Z6721 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z7831,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4284 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 Z771 48),(R Z5202 u90 90),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1879,Z6759,Z1879,Z1879⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z296 u66 66),(R Z4592 u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1038,(R Z5377 u90 90),Z1038,Z1038⟩,⟨(R u120 Z2072 120),Z6923,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3517⟩,⟨⟨Z450,(R Z4906 u84 84),Z450,Z450⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5607 u63 63) u96 96) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7248 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3759⟩,⟨⟨Z598,(R Z5058 u84 84),Z598,Z598⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5794 u107 107) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2757,Z7615,Z2757,Z2757⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4335 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R (R Z5257 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1922,Z6801,Z1922,Z1922⟩,Z3337⟩,⟨⟨(R u71 Z326 71),(R (R Z4692 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1101 u30 30),(R Z5418 u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2159 u44 44),Z6964,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3568⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4940 u90 90),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1379,(R (R Z5662 u63 63) u127 127),Z1379,Z1379⟩,⟨(R u121 Z2542 121),(R Z7303 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823⟩,⟨⟨Z641,(R Z5096 u84 84),Z641,Z641⟩,⟨(R u98 Z1744 98),(R Z5855 u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z7692 u28 28),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩,Z4104⟩⟩,⟨⟨⟨Z161,(R Z4430 u96 96),Z161,Z161⟩,⟨Z897,Z5299,Z897,Z897⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,Z3385⟩,⟨⟨(R u7 Z342 7),(R Z4749 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5469,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7056 u85 85),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3619⟩,⟨⟨(R Z541 u107 107),(R Z4983 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1447,Z5713,Z1447,Z1447⟩,⟨Z2625,(R Z7447 u28 28),Z2625,Z2625⟩,Z3868⟩,⟨⟨Z680,(R (R (R Z5137 u63 63) u84 84) u127 127),Z680,Z680⟩,⟨Z1788,Z6151,Z1788,Z1788⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7756 u28 28),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4515,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5346 u90 90) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2018 71),Z6886,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3446⟩,⟨⟨(R u1 Z392 1),Z4841,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u56 56),(R Z5540 u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7096,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3690⟩,⟨⟨Z581,(R Z5019 u124 124),Z581,Z581⟩,⟨Z1564,(R Z5755 u107 107),Z1564,Z1564⟩,⟨(R u52 Z2669 52),(R Z7578 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,(R Z3988 u90 90)⟩,⟨⟨(R u7 Z722 7),(R Z5178 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 Z1828 52),Z6728,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4296 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 Z777 48),(R Z5213 u107 107),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1898,Z6774,Z1898,Z1898⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4628,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5386 u90 90) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2086 57),(R Z6928 u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3524⟩,⟨⟨Z457,(R Z4910 u84 84),Z457,Z457⟩,⟨Z1358,(R (R Z5615 u96 96) u124 124),Z1358,Z1358⟩,⟨(R (R u48 (R Z2475 u44 44) 48) u64 64),(R Z7254 u28 28),(R (R u48 (R Z2475 u44 44) 48) u64 64),(R (R u48 (R Z2475 u44 44) 48) u64 64)⟩,Z3778⟩,⟨⟨Z618,(R Z5069 u84 84),Z618,Z618⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),Z7631,(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,Z4076⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z5264,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z6813,Z1928,Z1928⟩,Z3353⟩,⟨⟨(R u71 Z330 71),(R (R Z4708 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5433 u96 96),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R u98 Z2177 98),(R Z6994 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3589⟩,⟨⟨Z503,(R Z4947 u90 90),Z503,Z503⟩,⟨Z1386,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1386,Z1386⟩,⟨(R u121 Z2550 121),Z7378,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3833⟩,⟨⟨Z649,(R (R Z5102 u84 84) u96 96),Z649,Z649⟩,⟨(R u98 Z1752 98),(R (R (R Z5862 u63 63) u124 124) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2851 u63 63),(R Z7714 u44 44),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4466 u63 63) u96 96) u127 127),Z165,Z165⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5308 u124 124),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u7 Z1987 7),(R Z6845 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3412⟩,⟨⟨(R u71 Z362 71),(R (R Z4755 u84 84) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5484,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2318,Z7063,Z2318,Z2318⟩,Z3645⟩,⟨⟨Z546,Z4997,Z546,Z546⟩,⟨(R Z1472 u30 30),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2655,Z7469,Z2655,Z2655⟩,Z3876⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5144 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1792,(R Z6411 u28 28),Z1792,Z1792⟩,⟨(R u57 Z2941 57),(R Z7767 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨Z247,Z4524,Z247,Z247⟩,⟨Z971,(R Z5357 u90 90),Z971,Z971⟩,⟨(R u71 Z2023 71),Z6890,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3454⟩,⟨⟨(R u65 Z415 65),Z4860,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5550 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u62 (R u48 Z2362 48) 62),(R (R Z7133 u28 28) u44 44),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3708⟩,⟨⟨Z586,(R (R (R Z5028 u63 63) u107 107) u127 127),Z586,Z586⟩,⟨Z1590,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1590,Z1590⟩,⟨(R u52 Z2676 52),Z7585,(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z4010⟩,⟨⟨(R u71 Z736 71),(R Z5183 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1848 98),Z6735,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4262 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z795,(R (R Z5221 u63 63) u127 127),Z795,Z795⟩,⟨Z1903,(R Z6783 u28 28),Z1903,Z1903⟩,Z3321⟩,⟨⟨(R u7 Z317 7),(R Z4644 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1083,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1083,Z1083⟩,⟨(R u121 Z2115 121),Z6939,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3545⟩,⟨⟨Z462,(R Z4917 u84 84),Z462,Z462⟩,⟨Z1370,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1370,Z1370⟩,⟨(R (R u48 (R Z2480 u44 44) 48) u64 64),(R Z7283 u44 44),(R (R u48 (R Z2480 u44 44) 48) u64 64),(R (R u48 (R Z2480 u44 44) 48) u64 64)⟩,Z3794⟩,⟨⟨Z626,(R (R Z5077 u84 84) u90 90),Z626,Z626⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2781 62),(R (R (R Z7648 u28 28) u44 44) u85 85),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z859 u85 85),Z5273,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1945 u34 34),(R Z6824 u85 85),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z3372⟩,⟨⟨Z334,(R (R (R Z4731 u63 63) u124 124) u127 127),Z334,Z334⟩,⟨Z1129,Z5446,Z1129,Z1129⟩,⟨Z2209,Z7016,Z2209,Z2209⟩,Z3609⟩,⟨⟨Z515,Z4956,Z515,Z515⟩,⟨Z1390,(R (R Z5697 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2585 u34 34),(R Z7413 u28 28),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3854⟩,⟨⟨Z654,(R (R (R Z5125 u84 84) u96 96) u124 124),Z654,Z654⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R u120 Z2857 120),(R Z7736 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4478 u107 107),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z940,(R Z5317 u90 90),Z940,Z940⟩,⟨(R u7 Z1995 7),Z6866,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3424⟩,⟨⟨(R u71 Z366 71),(R (R Z4797 u90 90) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R (R Z5502 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R Z7070 u85 85),Z2334,Z2334⟩,Z3661⟩,⟨⟨Z557,Z5004,Z557,Z557⟩,⟨(R (R (R Z1497 u85 85) u94 94) u125 125),Z5738,(R (R (R Z1497 u85 85) u94 94) u125 125),(R (R (R Z1497 u85 85) u94 94) u125 125)⟩,⟨Z2659,(R Z7483 u44 44),Z2659,Z2659⟩,Z3881⟩,⟨⟨Z705,(R Z5152 u84 84),Z705,Z705⟩,⟨(R Z1813 u107 107),Z6715,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2947 57),Z7822,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z270,Z4560,Z270,Z270⟩,⟨(R u52 Z977 52),(R (R Z5364 u90 90) u107 107),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u48 Z2041 48),Z6895,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3471⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R (R Z5580 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2368 62),(R Z7163 u44 44),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3716⟩,⟨⟨Z590,Z5043,Z590,Z590⟩,⟨(R (R Z1602 u96 96) u127 127),Z5775,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u52 Z2686 52),(R Z7592 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z4028⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1855 98),Z6742,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u57 Z3022 57),(R Z4271 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30951 ok30951)
